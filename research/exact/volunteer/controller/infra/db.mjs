// D1 v2 database helpers, KV settings, 50-item events ring, alerts, and atomic run completion (Layer 2).

import { CAMPAIGN_ID_RE, iso, now } from '../lib/util.mjs';

export const LIVE = ['dispatched', 'running', 'collecting'];
export const LIVE_SQL = LIVE.map(x => `'${x}'`).join(',');
export const MAX_DEADLINE_HOURS = 24;
export const DEFAULT_INTERVAL_MIN = 5;
export const PRUNE_AFTER_MS = 6 * 3600 * 1000;
export const PRUNE_EVERY_MS = 6 * 3600 * 1000;
export const RECENT_RUNS_LIMIT = 100;
export const EVENTS_RING_LIMIT = 50;
export const SCAN_WARN_THRESHOLD = 500;
export const ALERT_KINDS = new Set(['error', 'expired', 'paused', 'refused', 'needs_sync', 'campaign_done', 'witness', 'test']);
export const ALERT_GAP_MS = 15 * 60 * 1000;

export const q = (env, sql, ...args) => env.DB.prepare(sql).bind(...args);
export const one = (env, sql, ...args) => q(env, sql, ...args).first();
export const rows = async (env, sql, ...args) => {
  const res = await q(env, sql, ...args).all();
  if (res?.meta?.rows_read > SCAN_WARN_THRESHOLD) {
    console.warn(`D1 high scan: ${res.meta.rows_read} rows_read on ${String(sql).slice(0, 100)}`);
  }
  return res.results || [];
};
export const exec = (env, sql, ...args) => q(env, sql, ...args).run();

export async function runBatch(env, stmts, onWarn) {
  const results = await env.DB.batch(stmts);
  for (const r of results) {
    if (r?.meta?.rows_read > SCAN_WARN_THRESHOLD) {
      const msg = `D1 high scan: ${r.meta.rows_read} rows_read`;
      console.warn(msg);
      if (onWarn) onWarn(msg);
    }
  }
  return results;
}

export function resetDbCaches() {
  // No runtime DDL cache in D1 v2; schema is applied at deploy time.
}

/** No-op in D1 v2: schema and indexes are applied at deploy time via schema.sql (0 cold-start DDL queries). */
export async function ensureIndexes(_env) {
  return;
}

/** Load entire scheduling state in 1 round-trip (<= 2F + 15 rows read forever). */
export async function loadScheduleSnapshot(env) {
  const [kvRes, activeRes, forksRes] = await runBatch(env, [
    q(env, 'SELECT k, v FROM kv'),
    q(env, 'SELECT * FROM active_runs'),
    q(env, 'SELECT * FROM forks'),
  ]);
  const kv = Object.fromEntries((kvRes?.results || []).map(r => [r.k, r.v]));
  return { kv, active: activeRes?.results || [], forks: forksRes?.results || [] };
}

export async function getSettings(env) {
  try { return Object.fromEntries((await rows(env, 'SELECT k, v FROM kv')).map(r => [r.k, r.v])); }
  catch { return {}; }
}

export async function setSetting(env, k, v) {
  if (v === null || v === undefined || v === '') await exec(env, 'DELETE FROM kv WHERE k = ?', k);
  else await exec(env, 'INSERT INTO kv (k, v) VALUES (?, ?) ON CONFLICT(k) DO UPDATE SET v = excluded.v', k, String(v));
}

export function kvUpsertStmt(env, k, v) {
  if (v === null || v === undefined || v === '') return q(env, 'DELETE FROM kv WHERE k = ?', k);
  return q(env, 'INSERT INTO kv (k, v) VALUES (?, ?) ON CONFLICT(k) DO UPDATE SET v = excluded.v', k, String(v));
}

export function parseEventsRing(raw) {
  if (!raw) return [];
  try {
    const arr = JSON.parse(raw);
    return Array.isArray(arr) ? arr : [];
  } catch {
    return [];
  }
}

export function appendEventsRing(raw, entries) {
  const list = parseEventsRing(raw);
  for (const e of entries) list.push(e);
  const trimmed = list.length > EVENTS_RING_LIMIT ? list.slice(list.length - EVENTS_RING_LIMIT) : list;
  return JSON.stringify(trimmed);
}

/** Return up to `limit` most-recent events (newest first) from kv.events_ring. */
export async function getEvents(env, limit = EVENTS_RING_LIMIT, kvObj = null) {
  const raw = kvObj ? kvObj.events_ring : (await one(env, "SELECT v FROM kv WHERE k = 'events_ring'"))?.v;
  const arr = parseEventsRing(raw);
  return arr.slice(-limit).reverse();
}

export function campaignUrls(env, settings) {
  const id = settings && CAMPAIGN_ID_RE.test(settings.campaign || '') ? settings.campaign : null;
  if (!id) return { campaignUrl: env.CAMPAIGN_URL, statusUrl: env.STATUS_URL };
  return {
    campaignUrl: String(env.CAMPAIGN_URL).replace(/\/campaigns\/[^/]+\/campaign\.json$/, `/campaigns/${id}/campaign.json`),
    statusUrl: String(env.STATUS_URL).replace(/\/ledger\/[^/]+\/status\.json$/, `/ledger/${id}/status.json`),
  };
}

export async function alert(env, kind, detail, force = false) {
  if (!env.ALERT_WEBHOOK || !/^https:\/\//.test(env.ALERT_WEBHOOK)) return false;
  const set = await getSettings(env);
  const last = Date.parse(set[`alert_at:${kind}`] || '');
  const held = Number(set[`alert_held:${kind}`] || 0);
  if (!force && Number.isFinite(last) && now(env) - last < ALERT_GAP_MS) {
    await setSetting(env, `alert_held:${kind}`, held + 1);
    return false;
  }
  const text = `PanDMONium ${kind}: ${String(detail).slice(0, 300)}` + (held ? ` (and ${held} more ${kind} since the last alert)` : '');
  const r = await fetch(env.ALERT_WEBHOOK, {
    method: 'POST',
    headers: { 'Content-Type': 'application/json' },
    body: JSON.stringify({ content: text, text }),
  });
  await env.DB.batch([
    kvUpsertStmt(env, `alert_at:${kind}`, iso(now(env))),
    kvUpsertStmt(env, `alert_held:${kind}`, ''),
  ]);
  return r.ok;
}

/** range_quorum: two owners disagree.  A count above the one already seen pauses the scheduler and
 *  alerts; after the operator resumes, only further conflicts pause it again. */
export async function noteConflicts(env, campaign, count, set) {
  const key = `conflicts_seen:${campaign}`;
  if (!Number.isInteger(count) || count <= Number(set[key] || 0)) return false;
  await env.DB.batch([
    kvUpsertStmt(env, key, count),
    kvUpsertStmt(env, 'paused', '1'),
  ]);
  const msg = `QUORUM CONFLICT: ${count} range(s) of campaign ${campaign} have two different answers; scheduler paused (see conflicts.ndjson)`;
  await log(env, 'conflict', msg);
  try { await alert(env, 'conflict', msg, true); } catch { /* an alert never stops the controller */ }
  return true;
}

/** Append an event to the 50-item ring buffer in kv.events_ring (1 read + 1 write). */
export async function log(env, kind, detail) {
  const row = await one(env, "SELECT v FROM kv WHERE k = 'events_ring'");
  const next = appendEventsRing(row?.v, [{ t: iso(now(env)), kind, detail: String(detail).slice(0, 300) }]);
  await exec(env, "INSERT INTO kv (k, v) VALUES ('events_ring', ?) ON CONFLICT(k) DO UPDATE SET v = excluded.v", next);
  if (ALERT_KINDS.has(kind)) {
    try { await alert(env, kind, detail); } catch { /* an alert never stops the controller */ }
  }
}

export function isRangeWus(wusText) {
  return typeof wusText === 'string' && /:\d/.test(wusText);
}

/** Atomically move a run from active_runs -> recent_runs (trimmed to <= 100 rows),
 *  freeing any legacy WU-mode live_wus/progress rows and running extra statements in one batch. */
export async function finish(env, runOrId, state, outcome, extra = []) {
  const run = typeof runOrId === 'string'
    ? await one(env, 'SELECT * FROM active_runs WHERE id = ?', runOrId)
    : runOrId;
  if (!run) return;
  const finished = iso(now(env));
  const stmts = [
    q(env, 'DELETE FROM active_runs WHERE id = ?', run.id),
    q(env, `INSERT INTO recent_runs (id, campaign, repo, wus, state, outcome, run_id, tasks_done, created, finished)
            VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?)`,
      run.id, run.campaign, run.repo, run.wus, state, JSON.stringify(outcome || {}),
      run.run_id ?? null, Number(run.tasks_done) || 0, run.created || finished, finished),
    q(env, `DELETE FROM recent_runs WHERE seq <= (SELECT COALESCE(MAX(seq), 0) - ? FROM recent_runs)`, RECENT_RUNS_LIMIT),
  ];
  if (!isRangeWus(run.wus)) {
    stmts.push(q(env, 'DELETE FROM live_wus WHERE assignment = ?', run.id));
    stmts.push(q(env, 'DELETE FROM progress WHERE assignment = ?', run.id));
  }
  stmts.push(...extra);
  await env.DB.batch(stmts);
}
