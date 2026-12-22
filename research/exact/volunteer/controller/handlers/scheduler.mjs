// Scheduler, stuck-state recovery, collect queue management, and D1 v2 batched dispatch (Layer 3).

import { iso, now, randomId } from '../lib/util.mjs';
import { MAX_RANGE_INTERVALS, intersectRanges, parseRanges, subtractRanges, takePending, takeRanges } from '../lib/intervals.mjs';
import {
  DEFAULT_MAX_PARTS_PER_RUN, DEFAULT_TARGET_RUN_MIN, HARD_MAX_PARTS_PER_RUN,
  estimateAssignmentWus, maxAssignmentWus, orderHint, partsOf,
} from '../lib/sizing.mjs';
import { budgetForkSlices } from '../lib/velocity.mjs';
import {
  DEFAULT_INTERVAL_MIN, MAX_DEADLINE_HOURS,
  appendEventsRing, campaignUrls, exec, finish, kvUpsertStmt, loadScheduleSnapshot, log, noteConflicts, one, q, rows, runBatch, setSetting,
} from '../infra/db.mjs';
import {
  cancelRun, dispatchCollect, ensureOwnFork, forkCurrent, getJson, gh, installationToken, ownerPaused, syncFork,
} from '../infra/github.mjs';

export const PAUSE_RETRY_MS = 6 * 3600 * 1000;
export const COLLECT_RETRY_MS = 20 * 60 * 1000;
export const MAX_COLLECT_DISPATCHES = 3;
export const MAX_COLLECT_IN_FLIGHT = 2;
export const MAX_DISPATCH_PER_PASS = 10;
export const STUCK_MS = 30 * 60 * 1000;
// range_quorum: a range collected this recently is not given out for its second run, because
// status.json may not show that run yet.
export const PENDING_SETTLE_MS = 15 * 60 * 1000;

export async function drainCollectQueue(env) {
  const collecting = await rows(env, `SELECT * FROM active_runs WHERE state = 'collecting' ORDER BY collect_dispatched ASC`);
  const inFlight = collecting.filter(a => (Number(a.collect_attempts) || 0) > 0).length;
  if (inFlight >= MAX_COLLECT_IN_FLIGHT) return 0;
  const queued = collecting.filter(a => (Number(a.collect_attempts) || 0) === 0).slice(0, MAX_COLLECT_IN_FLIGHT - inFlight);
  let started = 0;
  for (const a of queued) {
    await exec(env, 'UPDATE active_runs SET collect_dispatched = ?, collect_attempts = 1 WHERE id = ?', iso(now(env)), a.id);
    const status = await dispatchCollect(env, a, a.run_id);
    if (status !== 204) {
      await finish(env, a, 'failed', { reason: `collect dispatch status ${status}` });
      await log(env, 'error', `could not start queued vol-collect for ${a.repo} (status ${status})`);
    } else {
      started++;
      await log(env, 'run', `${a.repo}: dequeued run ${a.run_id} for collecting`);
    }
  }
  return started;
}

export async function runCompleted(env, a, run) {
  const runObj = { ...a, run_id: run.id };
  await exec(env, 'UPDATE active_runs SET run_id = ? WHERE id = ?', run.id, a.id);
  if (run.conclusion === 'skipped') {
    await finish(env, runObj, 'failed', { reason: 'run skipped' });
    await log(env, 'run', `${a.repo}: run skipped`);
    return;
  }
  if (run.conclusion === 'cancelled' || run.conclusion === 'failure') {
    let hasResult = false;
    try {
      const f = await one(env, 'SELECT installation_id FROM forks WHERE lower(repo) = lower(?)', a.repo);
      if (f) {
        const ar = await gh('GET', `/repos/${a.repo}/actions/runs/${run.id}/artifacts?name=result&per_page=10`,
          await installationToken(env, f.installation_id));
        if (ar.status === 200 && Array.isArray(ar.data?.artifacts)) {
          const totalCount = Number.isInteger(ar.data.total_count) ? ar.data.total_count : ar.data.artifacts.length;
          hasResult = totalCount > 0 && ar.data.artifacts.some(x => x.name === 'result' && !x.expired);
        }
      }
    } catch { hasResult = false; }
    if (!hasResult) {
      const reason = run.conclusion === 'cancelled' ? 'run cancelled' : 'run failure (no result artifact)';
      await finish(env, runObj, 'failed', { reason });
      await log(env, 'run', `${a.repo}: ${reason}`);
      return;
    }
  }
  const activeRow = await one(env, `SELECT COUNT(*) AS n FROM active_runs WHERE state = 'collecting' AND collect_attempts > 0`);
  const inFlight = Number(activeRow?.n) || 0;
  if (inFlight >= MAX_COLLECT_IN_FLIGHT) {
    await exec(env, `UPDATE active_runs SET state = 'collecting', collect_dispatched = ?, collect_attempts = 0 WHERE id = ?`,
      iso(now(env)), a.id);
    await log(env, 'run', `${a.repo}: run ${run.id} ended (${run.conclusion}), queued for collecting (${inFlight}/${MAX_COLLECT_IN_FLIGHT} in flight)`);
    return;
  }
  await exec(env, `UPDATE active_runs SET state = 'collecting', collect_dispatched = ?, collect_attempts = 1 WHERE id = ?`,
    iso(now(env)), a.id);
  const status = await dispatchCollect(env, runObj, run.id);
  if (status !== 204) {
    await finish(env, runObj, 'failed', { reason: `collect dispatch status ${status}` });
    await log(env, 'error', `could not start vol-collect for ${a.repo} (status ${status})`);
  } else {
    await log(env, 'run', `${a.repo}: run ${run.id} ended (${run.conclusion}), collecting`);
  }
}

async function partCosts(env, campaign) {
  const activeIds = (await rows(env, `SELECT id FROM active_runs WHERE campaign = ? AND state IN ('running','collecting')
                                      ORDER BY created DESC LIMIT 10`, campaign)).map(x => x.id);
  const recentIds = activeIds.length < 10
    ? (await rows(env, `SELECT id FROM recent_runs WHERE campaign = ? AND state = 'done'
                        ORDER BY seq DESC LIMIT ?`, campaign, 10 - activeIds.length)).map(x => x.id)
    : [];
  const ids = [...activeIds, ...recentIds];
  if (!ids.length) return [];
  const ph = ids.map(() => '?').join(',');
  return (await rows(env, `SELECT R, seconds AS s FROM progress
                           WHERE assignment IN (${ph}) AND state = 'done' AND seconds > 0 ORDER BY R LIMIT 500`, ...ids))
    .map(x => [x.R, x.s]);
}

export async function unstick(env, t, activeRuns = null) {
  const live = activeRuns ?? await rows(env, 'SELECT * FROM active_runs');
  const stuck = iso(t - STUCK_MS);
  let changed = false;

  for (const a of live) {
    if (a.state === 'dispatched' && a.created < stuck) {
      await finish(env, a, 'expired', { reason: 'the run did not start' }, [
        q(env, `UPDATE forks SET state = 'paused', suspended_reason = ?, updated = ? WHERE lower(repo) = lower(?) AND state = 'active'`,
          'the run did not start', iso(t), a.repo),
      ]);
      await log(env, 'expired', `${a.repo}: assignment ${a.id.slice(0, 8)} did not start within 30 minutes`);
      await cancelRun(env, a);
      changed = true;
    } else if (a.state === 'running' && a.run_id && a.created < stuck) {
      try {
        const f = await one(env, 'SELECT installation_id FROM forks WHERE lower(repo) = lower(?)', a.repo);
        if (!f) continue;
        const r = await gh('GET', `/repos/${a.repo}/actions/runs/${a.run_id}`, await installationToken(env, f.installation_id));
        if (r.status === 404) {
          await finish(env, a, 'failed', { reason: 'the run is gone' });
          await log(env, 'run', `${a.repo}: run ${a.run_id} is gone`);
          changed = true;
        } else if (r.status === 200 && r.data?.status === 'completed') {
          await runCompleted(env, a, { id: a.run_id, conclusion: r.data.conclusion });
          changed = true;
        }
      } catch { /* tried again at the next pass */ }
    } else if (a.state === 'collecting') {
      const attempts = Number(a.collect_attempts) || 0;
      if (!a.collect_dispatched) {
        await exec(env, 'UPDATE active_runs SET collect_dispatched = ?, collect_attempts = 1 WHERE id = ?', iso(t), a.id);
        changed = true;
        continue;
      }
      if (attempts === 0) continue;
      if (t - Date.parse(a.collect_dispatched) < COLLECT_RETRY_MS) continue;
      if (attempts >= MAX_COLLECT_DISPATCHES) {
        await finish(env, a, 'failed', { reason: 'collect did not finish' });
        await log(env, 'error', `${a.repo}: collect did not finish`);
        changed = true;
        continue;
      }
      await exec(env, 'UPDATE active_runs SET collect_dispatched = ?, collect_attempts = collect_attempts + 1 WHERE id = ?', iso(t), a.id);
      const status = await dispatchCollect(env, a, a.run_id);
      await log(env, 'run', `${a.repo}: collect started again (start ${attempts + 1} of ${MAX_COLLECT_DISPATCHES}, status ${status})`);
      changed = true;
    }
  }
  if (live.some(a => a.state === 'collecting' && (Number(a.collect_attempts) || 0) === 0)) {
    try {
      const dequeued = await drainCollectQueue(env);
      if (dequeued > 0) changed = true;
    } catch { /* retried on next pass */ }
  }
  return changed;
}

/** D1 v2 is self-bounding (active_runs <= F, recent_runs <= 100, events_ring <= 50): 0-query no-op. */
export async function prune(_env) {
  return { skipped: true };
}

export async function schedule(env, opts = {}) {
  let { kv: set, active, forks: allForks } = await loadScheduleSnapshot(env);
  const t = now(env);
  if ((opts.cron || opts.event) && set.paused === '1') return { assigned: 0, skipped: 'paused' };
  if (opts.cron) {
    const every = Math.max(5, Number(set.interval_min) || DEFAULT_INTERVAL_MIN);
    const last = Date.parse(String(set.last_pass || '').split(' ')[0]);
    if (Number.isFinite(last) && t - last < every * 60 * 1000 - 30 * 1000) return { assigned: 0, skipped: 'interval' };
  }

  let didWrite = false;
  const { campaignUrl, statusUrl } = campaignUrls(env, opts.campaign ? { campaign: opts.campaign } : set);
  let c, st;
  try { [c, st] = await Promise.all([getJson(campaignUrl, env), getJson(statusUrl, env)]); }
  catch (e) {
    await log(env, 'error', `scheduler: ${e.message}`);
    if (!opts.cron) await setSetting(env, 'last_pass', `${iso(t)} manual`);
    return { assigned: 0, error: e.message };
  }
  if (!opts.dry && await noteConflicts(env, c.id, st.conflict_count, set)) {
    return { assigned: 0, skipped: 'paused' };
  }
  // range_quorum: need0 is always empty in range mode, and done means confirmed
  const allSettled = st.range_quorum === 2
    ? Boolean(st.complete)
    : Array.isArray(st.need0) && !st.need0.length && !(st.need1 || []).length;
  if (!opts.dry && allSettled && !set[`done_alerted:${c.id}`]) {
    await setSetting(env, `done_alerted:${c.id}`, iso(t));
    await log(env, 'campaign_done', `campaign ${c.id} has every work unit settled (${st.accepted} accepted)`);
    didWrite = true;
  }
  if (!c.runner || !Array.isArray(st.need0)) {
    await log(env, 'error', 'scheduler: the campaign has no runner block');
    if (!opts.cron) await setSetting(env, 'last_pass', `${iso(t)} manual`);
    return { assigned: 0, error: 'no runner block' };
  }

  // Legacy WU-mode held set (stored in kv.accepted_wus:<camp>, 0 extra tables).
  const accWusKey = `accepted_wus:${c.id}`;
  let heldArr = [];
  try { heldArr = JSON.parse(set[accWusKey] || '[]'); if (!Array.isArray(heldArr)) heldArr = []; } catch { heldArr = []; }
  const held = new Set(heldArr);
  if (held.size > 0) {
    const need0Set = new Set(st.need0);
    const trimmed = heldArr.filter(w => need0Set.has(w));
    if (trimmed.length !== heldArr.length) {
      await setSetting(env, accWusKey, trimmed.length ? JSON.stringify(trimmed) : '');
      didWrite = true;
    }
  }

  const r = { ...c.runner };
  const maxParts = Number(set.max_parts_per_run) >= 1 ? Math.min(Math.floor(Number(set.max_parts_per_run)), HARD_MAX_PARTS_PER_RUN) : DEFAULT_MAX_PARTS_PER_RUN;
  if (Number(set.assignment_wus) >= 1) r.assignment_wus = Math.min(Math.floor(Number(set.assignment_wus)), maxAssignmentWus(c, HARD_MAX_PARTS_PER_RUN));
  if (Number(set.deadline_hours) > 0) r.deadline_hours = Math.min(Number(set.deadline_hours), MAX_DEADLINE_HOURS);

  const nowIso = iso(t);
  const expiredIds = new Set();
  for (const a of active) {
    if (a.deadline && a.deadline < nowIso) {
      await finish(env, a, 'expired', { reason: 'deadline passed' });
      await log(env, 'expired', `${a.repo}: assignment ${a.id.slice(0, 8)} passed its deadline`);
      await cancelRun(env, a);
      expiredIds.add(a.id);
      didWrite = true;
    }
  }
  const remainingActive = expiredIds.size ? active.filter(a => !expiredIds.has(a.id)) : active;
  if (await unstick(env, t, remainingActive)) didWrite = true;

  const pauseCutoff = iso(t - PAUSE_RETRY_MS);
  const toUnpause = allForks.filter(f =>
    f.state === 'paused'
    && !['paused by admin', 'by the operator'].includes(f.suspended_reason || '')
    && f.updated && f.updated < pauseCutoff
  );
  if (toUnpause.length > 0) {
    await exec(env, `UPDATE forks SET state = 'active', suspended_reason = NULL, updated = ? WHERE state = 'paused' AND COALESCE(suspended_reason, '') NOT IN ('paused by admin', 'by the operator') AND updated < ?`,
      nowIso, pauseCutoff);
    didWrite = true;
  }

  const hasOwnFork = env.REPO && allForks.some(f => String(f.repo).toLowerCase() === String(env.REPO).toLowerCase());
  if (!hasOwnFork && !opts.cron) {
    await ensureOwnFork(env);
    const snap2 = await loadScheduleSnapshot(env);
    set = snap2.kv; active = snap2.active; allForks = snap2.forks;
  } else if (didWrite) {
    const snap2 = await loadScheduleSnapshot(env);
    set = snap2.kv; active = snap2.active; allForks = snap2.forks;
  }

  const liveRepos = new Set(active.map(a => a.repo));
  const eligible = allForks
    .filter(f => ['active', 'needs_sync', 'owner_paused'].includes(f.state) && !liveRepos.has(f.repo))
    .sort((a, b) => {
      const aHas = a.last_dispatched ? 1 : 0;
      const bHas = b.last_dispatched ? 1 : 0;
      if (aHas !== bHas) return aHas - bHas;
      if (a.last_dispatched && b.last_dispatched && a.last_dispatched !== b.last_dispatched) {
        return a.last_dispatched.localeCompare(b.last_dispatched);
      }
      return (a.installation_id || 0) - (b.installation_id || 0);
    });
  const forks = opts.only ? eligible : eligible.slice(0, MAX_DISPATCH_PER_PASS);

  let assigned = 0;
  const reasons = [];
  if (!forks.length) reasons.push('no idle active forks');

  const isRange = c.mode === 'range' && Number(c.total_tasks) >= 1;
  const readTaken = async () => new Set((await rows(env, 'SELECT wu FROM live_wus WHERE campaign = ?', c.id)).map(x => x.wu));
  let taken = isRange ? new Set() : await readTaken();
  let freeRangePool = [];
  const isQuorum = isRange && st.range_quorum === 2;
  let notForSecondRun = [];
  if (isRange) {
    const liveIvs = [];
    for (const row of active) {
      if (row.campaign !== c.id) continue;
      try { liveIvs.push(...parseRanges(JSON.parse(row.wus || '[]'))); } catch { /* ignore */ }
    }
    const accKey = `accepted_ranges:${c.id}`;
    let accRaw = [];
    try { accRaw = parseRanges(JSON.parse(set[accKey] || '[]')); } catch { accRaw = []; }
    const accActive = accRaw.length ? intersectRanges(accRaw, st.remaining || []) : [];
    if (accRaw.length && JSON.stringify(accActive) !== JSON.stringify(accRaw)) {
      await setSetting(env, accKey, accActive.length ? JSON.stringify(accActive) : '');
      didWrite = true;
    }
    freeRangePool = subtractRanges(subtractRanges(st.remaining || [], liveIvs), accActive);
    if (isQuorum) {
      notForSecondRun = [...liveIvs];
      const recent = await rows(env, `SELECT wus FROM recent_runs WHERE campaign = ? AND state = 'done' AND finished > ? ORDER BY seq DESC LIMIT 100`,
        c.id, iso(t - PENDING_SETTLE_MS));
      for (const row of recent) {
        try { notForSecondRun.push(...parseRanges(JSON.parse(row.wus || '[]'))); } catch { /* ignore */ }
      }
    }
  }

  // Fast exit when idle and no forks to consider: 0 D1 writes on idle cron ticks!
  if (!forks.length) {
    if (!opts.cron || didWrite) {
      await setSetting(env, 'last_pass', `${iso(t)} ${opts.cron ? 'cron' : 'manual'}`);
    }
    return { assigned: 0, reasons };
  }

  // tasks run so far, each run counted once (total_nodes counts both runs under range_quorum)
  const runTasks = isQuorum ? (st.covered_tasks ?? 0) + (st.done ?? 0) : st.done ?? st.covered_tasks ?? 0;
  let secondBudgets = null;

  let costs = null;
  const useStride = !isRange && !opts.only && !opts.dry && !(Array.isArray(opts.wus) && opts.wus.length);
  const targetMin = set.target_run_minutes === undefined || set.target_run_minutes === '' ? DEFAULT_TARGET_RUN_MIN : Number(set.target_run_minutes);
  const freeOpenCount = isRange ? freeRangePool.reduce((s, [a, b]) => s + (b - a), 0) : st.need0.filter(w => !taken.has(w) && !held.has(w)).length;
  const totalActiveForks = Math.max(forks.length, allForks.filter(f => ['active', 'needs_sync', 'owner_paused'].includes(f.state)).length);
  const sizing = opts.dry || isRange
    ? { wus: r.assignment_wus }
    : await estimateAssignmentWus(env, c.id, c.wu_size, r.assignment_wus, targetMin, freeOpenCount, totalActiveForks, targetMin === 0 ? HARD_MAX_PARTS_PER_RUN : maxParts);
  r.assignment_wus = sizing.wus;
  let remForks = (useStride || isRange) ? eligible.length : 1;
  const rangeBudgets = isRange
    ? budgetForkSlices(
        eligible.map(fk => ({ ...fk, max_jobs: fk.max_jobs ?? r.max_jobs ?? 20 })),
        c.id,
        freeRangePool.reduce((s, [a, b]) => s + (b - a), 0),
        { done: runTasks, total_nodes: st.total_nodes ?? st.totals?.nodes ?? 0 },
      )
    : null;

  // Pre-filter forks (backoff, ownerPaused, forkCurrent/syncFork)
  const readyForks = [];
  for (const f of forks) {
    if (opts.only && f.repo.toLowerCase() !== String(opts.only).toLowerCase()) continue;
    const useFairDiv = useStride || isRange;
    const strideNow = useFairDiv ? Math.max(1, remForks) : 1;
    if (useFairDiv && remForks > 0) remForks--;

    if (!opts.only && f.backoff_until && Date.parse(f.backoff_until) > now(env)) {
      reasons.push(`${f.repo}: backoff until ${f.backoff_until}`);
      continue;
    }

    const off = await ownerPaused(env, f);
    if (off === true) {
      if (f.state !== 'owner_paused') {
        await exec(env, `UPDATE forks SET state = 'owner_paused', suspended_reason = ?, updated = ? WHERE installation_id = ?`,
          'paused by its owner (the vol-run workflow is disabled)', iso(now(env)), f.installation_id);
        await log(env, 'fork', `${f.repo} was paused by its owner`);
        didWrite = true;
      }
      reasons.push(`${f.repo}: owner_paused`);
      continue;
    }
    if (f.state === 'owner_paused') {
      if (off !== false) { reasons.push(`${f.repo}: owner_paused`); continue; }
      await exec(env, `UPDATE forks SET state = 'active', suspended_reason = NULL, updated = ? WHERE installation_id = ?`, iso(now(env)), f.installation_id);
      await log(env, 'fork', `${f.repo} was resumed by its owner`);
      f.state = 'active';
      didWrite = true;
    }

    let cur = await forkCurrent(env, f, r.min_commit);
    if (cur === false) {
      const sr = await syncFork(env, f);
      if (sr.ok) {
        await exec(env, `UPDATE forks SET state = 'active', suspended_reason = NULL, updated = ? WHERE installation_id = ?`,
          iso(now(env)), f.installation_id);
        await log(env, 'fork', `${f.repo}: auto-synced with upstream`);
        f.state = 'active';
        cur = true;
        didWrite = true;
      } else {
        const why = sr.status === 403
          ? 'auto-sync denied (grant Contents+Workflows write on App) or press "Sync fork" on GitHub'
          : sr.status === 409
            ? 'auto-sync conflict (fork has own commits): press "Sync fork", then "Discard commits"'
            : 'older than min_commit: press "Sync fork" on GitHub';
        if (f.state !== 'needs_sync') {
          await exec(env, `UPDATE forks SET state = 'needs_sync', suspended_reason = ?, updated = ? WHERE installation_id = ?`,
            why, iso(now(env)), f.installation_id);
          await log(env, 'needs_sync', `${f.repo}: ${why}`);
        } else {
          await exec(env, `UPDATE forks SET suspended_reason = ?, updated = ? WHERE installation_id = ?`,
            why, iso(now(env)), f.installation_id);
        }
        didWrite = true;
        reasons.push(`${f.repo}: needs_sync`);
        continue;
      }
    }
    if (cur === 'own') {
      const why = 'the fork has own commits on its branch: press "Sync fork", then "Discard commits"';
      if (f.state !== 'needs_sync') {
        await exec(env, `UPDATE forks SET state = 'needs_sync', suspended_reason = ?, updated = ? WHERE installation_id = ?`,
          why, iso(now(env)), f.installation_id);
        await log(env, 'needs_sync', `${f.repo}: the fork has commits of its own; its owner must discard them`);
        didWrite = true;
      }
      reasons.push(`${f.repo}: needs_sync`);
      continue;
    }
    if (f.state === 'needs_sync') {
      if (cur !== true) { reasons.push(`${f.repo}: needs_sync`); continue; }
      await exec(env, `UPDATE forks SET state = 'active', suspended_reason = NULL, updated = ? WHERE installation_id = ?`, iso(now(env)), f.installation_id);
      await log(env, 'fork', `${f.repo} is synced and active again`);
      didWrite = true;
    }

    readyForks.push({ f, strideNow });
  }

  const dispatchLogs = [];

  if (isRange && readyForks.length > 0) {
    // Prepare up to MAX_DISPATCH_PER_PASS slices and commit them in 1 single env.DB.batch!
    const planned = [];
    for (const { f, strideNow } of readyForks) {
      const remTasks = freeRangePool.reduce((s, [a, b]) => s + (b - a), 0);
      let slice, rest = freeRangePool;
      const second = remTasks <= 0 && isQuorum;
      if (second) {
        const pendingLen = (st.pending || []).reduce((s, [a, b]) => s + (b - a), 0);
        if (secondBudgets === null) {
          secondBudgets = budgetForkSlices(forks.map(fk => ({ ...fk, max_jobs: fk.max_jobs ?? r.max_jobs ?? 20 })),
            c.id, pendingLen, { done: runTasks, total_nodes: st.total_nodes ?? 0 });
        }
        const share = Math.max(1, secondBudgets.get(f.repo) || Math.ceil(pendingLen / forks.length));
        slice = takePending(st.pending, f.repo.split('/')[0], notForSecondRun, share, MAX_RANGE_INTERVALS);
      } else {
        if (remTasks <= 0) { reasons.push(`${f.repo}: no open tasks left`); continue; }
        const share = Math.min(remTasks, Math.max(1, rangeBudgets?.get(f.repo) ?? Math.ceil(remTasks / Math.max(1, strideNow))));
        ({ taken: slice, rest } = takeRanges(freeRangePool, share, MAX_RANGE_INTERVALS));
      }
      if (!slice.length) { reasons.push(`${f.repo}: no open tasks left`); continue; }
      const rangeTokens = slice.map(([a, b]) => `${a}:${b}`);
      const id = randomId();
      const created = iso(now(env));
      const deadline = iso(now(env) + r.deadline_hours * 3600 * 1000);
      planned.push({
        f,
        made: { id, campaign: c.id, repo: f.repo, wus: JSON.stringify(rangeTokens), tokens: rangeTokens, created, deadline, tasks: slice.reduce((s, [a, b]) => s + (b - a), 0), second },
      });
      freeRangePool = rest;
      if (second) notForSecondRun = [...notForSecondRun, ...slice];
    }

    const reserved = [];
    if (planned.length > 0) {
      const batchStmts = [];
      for (const { f, made } of planned) {
        batchStmts.push(q(env, `INSERT INTO active_runs (id, campaign, repo, wus, state, created, deadline, attempts, requests) VALUES (?, ?, ?, ?, 'dispatched', ?, ?, 1, 0)`,
          made.id, c.id, f.repo, made.wus, made.created, made.deadline));
        batchStmts.push(q(env, `UPDATE forks SET last_dispatched = ? WHERE installation_id = ?`, made.created, f.installation_id));
      }
      try {
        await env.DB.batch(batchStmts);
        reserved.push(...planned);
        didWrite = true;
      } catch {
        // Fallback to per-fork insert if a concurrent pass raced on one fork's UNIQUE(repo).
        for (const item of planned) {
          try {
            await env.DB.batch([
              q(env, `INSERT INTO active_runs (id, campaign, repo, wus, state, created, deadline, attempts, requests) VALUES (?, ?, ?, ?, 'dispatched', ?, ?, 1, 0)`,
                item.made.id, c.id, item.f.repo, item.made.wus, item.made.created, item.made.deadline),
              q(env, `UPDATE forks SET last_dispatched = ? WHERE installation_id = ?`, item.made.created, item.f.installation_id),
            ]);
            reserved.push(item);
            didWrite = true;
          } catch (e) {
            reasons.push(`${item.f.repo}: range insert error (${String(e?.message || e).slice(0, 120)})`);
          }
        }
      }
    }

    const clearBackoffStmts = [];
    for (const { f, made } of reserved) {
      const inputs = { assignment: made.id, campaign: c.id, wus: made.tokens.join(','), controller: env.CONTROLLER_URL };
      const send = async () => {
        try {
          return await gh('POST', `/repos/${f.repo}/actions/workflows/vol-run.yml/dispatches`, await installationToken(env, f.installation_id),
            { ref: f.default_branch || 'main', inputs });
        } catch (e) { return { status: 0, data: { message: e.message }, retryAfterMs: 0 }; }
      };
      let res = await send();
      if (res.status === 429 || res.status >= 500) res = await send();
      if (res.status === 204) {
        assigned++;
        if (f.backoff_until || f.backoff_tries) {
          clearBackoffStmts.push(q(env, `UPDATE forks SET backoff_until = NULL, backoff_tries = 0 WHERE installation_id = ?`, f.installation_id));
        }
        dispatchLogs.push({
          t: iso(now(env)),
          kind: 'dispatch',
          detail: `${f.repo}: ${made.second ? 'second-run' : 'liquid'} slice ${made.tasks.toLocaleString()} tasks (1/${forks.length}: ${made.tokens.slice(0, 4).join(',')}${made.tokens.length > 4 ? ',…' : ''})`.slice(0, 300),
        });
      } else if (res.status === 429 || res.status >= 500) {
        const tries = (Number(f.backoff_tries) || 0) + 1;
        const baseMs = Math.min(3600 * 1000, 5 * 60 * 1000 * Math.pow(2, Math.min(tries - 1, 4)));
        const waitMs = Math.max(baseMs, Number(res.retryAfterMs) || 0);
        const until = iso(now(env) + waitMs);
        await finish(env, made, 'failed', { reason: `transient GitHub error (${res.status}), retrying after ${until}` }, [
          q(env, `UPDATE forks SET backoff_until = ?, backoff_tries = ? WHERE installation_id = ?`, until, tries, f.installation_id),
        ]);
        reasons.push(`${f.repo}: transient ${res.status} (backoff until ${until})`);
      } else {
        const msg = String(res.data?.message || '');
        const why = res.status === 404
          ? 'fork deleted or inaccessible (status 404): reinstall App or remove fork'
          : res.status === 409
            ? 'fork main has diverged (status 409): press "Sync fork" -> "Discard commits"'
            : (res.status === 403 || /disabled|not enabled/i.test(msg))
              ? `Actions are off in the fork (status ${res.status}): enable them on its Actions tab`
              : `dispatch failed (status ${res.status}${msg ? ': ' + msg.slice(0, 100) : ''})`;
        await finish(env, made, 'failed', { reason: why }, [
          q(env, `UPDATE forks SET state = 'paused', suspended_reason = ?, updated = ? WHERE installation_id = ?`, why, iso(now(env)), f.installation_id),
        ]);
        await log(env, 'paused', `${f.repo}: ${why}`);
        reasons.push(`${f.repo}: ${why}`);
      }
    }
    if (clearBackoffStmts.length || dispatchLogs.length) {
      const stmts = [...clearBackoffStmts];
      if (dispatchLogs.length) {
        const curRing = (await one(env, "SELECT v FROM kv WHERE k = 'events_ring'"))?.v;
        stmts.push(kvUpsertStmt(env, 'events_ring', appendEventsRing(curRing, dispatchLogs)));
      }
      await env.DB.batch(stmts);
    }
  } else if (!isRange) {
    // Legacy WU mode
    for (const { f, strideNow } of readyForks) {
      let made = null;
      for (let attempt = 0; attempt < 3 && !made; attempt++) {
        if (attempt > 0) taken = await readTaken();
        let wus = st.need0.filter(w => !taken.has(w) && !held.has(w)).sort((x, y) => x - y);
        if (Array.isArray(opts.wus) && opts.wus.length) { const want = new Set(opts.wus); wus = wus.filter(w => want.has(w)); }
        if (useStride && strideNow > 1) wus = wus.filter((_, i) => i % strideNow === 0);
        wus = wus.slice(0, r.assignment_wus);
        if (opts.dry) {
          const w = Number.isInteger(opts.wus?.[0]) ? opts.wus[0] : 0;
          wus = w >= 0 && w * c.wu_size < c.M && !taken.has(w) ? [w] : [];
        }
        if (!wus.length) { reasons.push(`${f.repo}: no open WUs left`); break; }
        const id = randomId();
        const created = iso(now(env));
        const deadline = iso(now(env) + r.deadline_hours * 3600 * 1000);
        try {
          const liveStmts = [];
          for (let i = 0; i < wus.length; i += 30) {
            const chunk = wus.slice(i, i + 30);
            const vals = chunk.map(() => '(?, ?, ?)').join(',');
            const args = [];
            for (const w of chunk) args.push(c.id, w, id);
            liveStmts.push(q(env, `INSERT INTO live_wus (campaign, wu, assignment) VALUES ${vals}`, ...args));
          }
          await env.DB.batch([
            q(env, `INSERT INTO active_runs (id, campaign, repo, wus, state, created, deadline, attempts, requests) VALUES (?, ?, ?, ?, 'dispatched', ?, ?, 1, 0)`,
              id, c.id, f.repo, JSON.stringify(wus), created, deadline),
            q(env, `UPDATE forks SET last_dispatched = ? WHERE installation_id = ?`, created, f.installation_id),
            ...liveStmts,
          ]);
          made = { id, campaign: c.id, repo: f.repo, wus: JSON.stringify(wus), list: wus, created, deadline };
          for (const w of wus) taken.add(w);
          didWrite = true;
        } catch (e) {
          if (attempt === 2) {
            const msg = String(e?.message || e);
            reasons.push(`${f.repo}: batch error (${msg.slice(0, 120)})`);
            if (!/UNIQUE constraint/i.test(msg)) await log(env, 'error', `${f.repo}: assignment batch failed: ${msg}`);
          }
        }
      }
      if (!made) continue;

      if (costs === null) costs = await partCosts(env, c.id);
      const order = orderHint(partsOf(c, made.list), costs);
      const inputs = { assignment: made.id, campaign: c.id, wus: made.list.join(','), controller: env.CONTROLLER_URL, ...(order ? { order } : {}) };
      const send = async () => {
        try {
          return await gh('POST', `/repos/${f.repo}/actions/workflows/vol-run.yml/dispatches`, await installationToken(env, f.installation_id),
            { ref: f.default_branch || 'main', inputs });
        } catch (e) { return { status: 0, data: { message: e.message }, retryAfterMs: 0 }; }
      };
      let res = await send();
      if (res.status === 429 || res.status >= 500) res = await send();
      if (res.status === 204) {
        assigned++;
        if (f.backoff_until || f.backoff_tries) {
          await exec(env, `UPDATE forks SET backoff_until = NULL, backoff_tries = 0 WHERE installation_id = ?`, f.installation_id);
        }
        dispatchLogs.push({
          t: iso(now(env)),
          kind: 'dispatch',
          detail: `${f.repo}: ${opts.dry ? 'dry run, campaign ' + c.id + ', ' : ''}work units ${made.list.join(',')}`.slice(0, 300),
        });
      } else if (res.status === 429 || res.status >= 500) {
        const tries = (Number(f.backoff_tries) || 0) + 1;
        const baseMs = Math.min(3600 * 1000, 5 * 60 * 1000 * Math.pow(2, Math.min(tries - 1, 4)));
        const waitMs = Math.max(baseMs, Number(res.retryAfterMs) || 0);
        const until = iso(now(env) + waitMs);
        await finish(env, made, 'failed', { reason: `transient GitHub error (${res.status}), retrying after ${until}` }, [
          q(env, `UPDATE forks SET backoff_until = ?, backoff_tries = ? WHERE installation_id = ?`, until, tries, f.installation_id),
        ]);
        reasons.push(`${f.repo}: transient ${res.status} (backoff until ${until})`);
      } else {
        const msg = String(res.data?.message || '');
        const why = res.status === 404
          ? 'fork deleted or inaccessible (status 404): reinstall App or remove fork'
          : res.status === 409
            ? 'fork main has diverged (status 409): press "Sync fork" -> "Discard commits"'
            : (res.status === 403 || /disabled|not enabled/i.test(msg))
              ? `Actions are off in the fork (status ${res.status}): enable them on its Actions tab`
              : `dispatch failed (status ${res.status}${msg ? ': ' + msg.slice(0, 100) : ''})`;
        await finish(env, made, 'failed', { reason: why }, [
          q(env, `UPDATE forks SET state = 'paused', suspended_reason = ?, updated = ? WHERE installation_id = ?`, why, iso(now(env)), f.installation_id),
        ]);
        await log(env, 'paused', `${f.repo}: ${why}`);
        reasons.push(`${f.repo}: ${why}`);
      }
    }
    if (dispatchLogs.length) {
      const curRing = (await one(env, "SELECT v FROM kv WHERE k = 'events_ring'"))?.v;
      await exec(env, "INSERT INTO kv (k, v) VALUES ('events_ring', ?) ON CONFLICT(k) DO UPDATE SET v = excluded.v",
        appendEventsRing(curRing, dispatchLogs));
    }
  }

  if (!opts.cron || didWrite) {
    await setSetting(env, 'last_pass', `${iso(t)} ${opts.cron ? 'cron' : 'manual'}`);
  }
  return { assigned, reasons };
}
