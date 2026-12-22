// Public GET /status, /badge/<owner>.svg, leaderboard, and campaign metadata caching (Layer 3).

import { CORS, iso, now } from '../lib/util.mjs';
import {
  DEFAULT_INTERVAL_MIN, LIVE, campaignUrls, getEvents, getSettings, isRangeWus, q, rows, runBatch,
} from '../infra/db.mjs';
import { getJson } from '../infra/github.mjs';

export const STATUS_CACHE_S = 60;
export const FINISHED_SHOWN = 20;

let statusMemo = null;
let infoMemo = null;
let creditMemo = null;

export function resetStatusCaches() {
  statusMemo = null;
  infoMemo = null;
  creditMemo = null;
}

export function needOf(f) {
  if (f.state === 'needs_sync') return /own commits/.test(f.suspended_reason || '') ? 'own' : 'sync';
  if (f.state === 'owner_paused') return 'resume';
  if (f.state === 'paused' && /actions/i.test(f.suspended_reason || '')) return 'actions';
  return null;
}

export function buildLeaderboard(st, liveRows = []) {
  if (!st || typeof st !== 'object') return [];
  const credit = st.credit || {};
  const nodes = st.nodes || {};
  const elapsed = st.elapsed_s || {};
  const total = Number(st.total_tasks || st.n_wus) || 0;
  const liveByOwner = new Map();
  for (const a of liveRows) {
    const owner = String(a.repo || '').split('/')[0].toLowerCase();
    if (!owner) continue;
    const prev = liveByOwner.get(owner) || { vms_done: 0, tasks_done: 0, nodes_done: 0, cpu_secs: 0 };
    prev.vms_done += Number(a.vms_done) || 0;
    prev.tasks_done += Number(a.tasks_done) || 0;
    prev.nodes_done += Number(a.nodes_done) || 0;
    prev.cpu_secs += Number(a.cpu_secs) || 0;
    liveByOwner.set(owner, prev);
  }
  const owners = new Set([...Object.keys(credit), ...Object.keys(nodes), ...liveByOwner.keys()]);
  return [...owners].map(owner => {
    const k = owner.toLowerCase();
    const cVal = Number(credit[k] ?? credit[owner]) || 0;
    const nVal = Number(nodes[k] ?? nodes[owner]) || 0;
    const eVal = Number(elapsed[k] ?? elapsed[owner]) || 0;
    const live = liveByOwner.get(k) || { vms_done: 0, tasks_done: 0, nodes_done: 0, cpu_secs: 0 };
    return {
      owner: k,
      tasks: cVal,
      pct: total > 0 ? Math.round((cVal / total) * 10000) / 100 : 0,
      nodes: nVal,
      elapsed_s: Math.round(eVal * 10) / 10,
      mnodes_per_sec: eVal > 0 ? Math.round((nVal / eVal / 1e6) * 100) / 100 : 0,
      live,
    };
  }).sort((a, b) => b.tasks - a.tasks || b.nodes - a.nodes || a.owner.localeCompare(b.owner));
}

export async function pace(env, totals, recentList = null) {
  const since = iso(now(env) - 24 * 3600 * 1000);
  const recent = recentList ?? await rows(env, `SELECT wus, state, outcome, tasks_done, finished FROM recent_runs ORDER BY seq DESC LIMIT 100`);
  let perDay = 0;
  for (const r of recent) {
    if (r.state !== 'done' || !r.finished || r.finished <= since) continue;
    if (totals?.mode === 'range') {
      let ta = null;
      try { const o = JSON.parse(r.outcome || '{}'); if (Number.isFinite(Number(o.tasks_accepted))) ta = Number(o.tasks_accepted); } catch {}
      perDay += ta ?? (Number(r.tasks_done) || 0);
    } else {
      try { perDay += JSON.parse(r.wus || '[]').length; } catch {}
    }
  }
  const left = totals && Number.isFinite(totals.n_wus) ? Math.max(0, totals.n_wus - (totals.accepted || 0)) : null;
  return { wus_per_day: perDay, eta_hours: perDay && left !== null ? Math.round((left / perDay) * 24 * 10) / 10 : null };
}

export async function campaignInfo(env, set) {
  const url = campaignUrls(env, set).campaignUrl;
  const t = now(env);
  const ttl = infoMemo && infoMemo.info !== null ? 600 * 1000 : 15 * 1000;
  if (infoMemo && infoMemo.url === url && t - infoMemo.t < ttl) return infoMemo.info;
  let info = null;
  try {
    const c = await getJson(url, env);
    info = {
      id: c.id, N: c.N, P: c.P, M: c.M, wu_size: c.wu_size,
      mode: c.mode || 'wu', total_tasks: c.total_tasks || null,
      targets: (c.targets || []).filter(x => c.N < x.L).map(x => ({ name: x.name, L: x.L })),
    };
  } catch { info = null; }
  infoMemo = { t, url, info };
  return info;
}

export async function status(env) {
  const [forksRes, activeRes, recentRes, kvRes] = await runBatch(env, [
    q(env, `SELECT owner, repo, state, suspended_reason FROM forks WHERE state != 'removed' ORDER BY owner`),
    q(env, `SELECT id, campaign, repo, wus, state, created, deadline, run_id,
                   COALESCE(vms_done, 0) AS vms_done, COALESCE(tasks_done, 0) AS tasks_done,
                   COALESCE(nodes_done, 0) AS nodes_done, COALESCE(cpu_secs, 0) AS cpu_secs
            FROM active_runs ORDER BY created DESC`),
    q(env, `SELECT id, campaign, repo, wus, state, outcome, run_id, tasks_done, created, finished
            FROM recent_runs ORDER BY seq DESC LIMIT 100`),
    q(env, `SELECT k, v FROM kv`),
  ]);
  const forks = forksRes?.results || [];
  const liveRows = activeRes?.results || [];
  const allRecent = recentRes?.results || [];
  const recentRows = allRecent.slice(0, FINISHED_SHOWN);
  const set = Object.fromEntries((kvRes?.results || []).map(r => [r.k, r.v]));

  const wuLiveIds = liveRows.filter(a => !isRangeWus(a.wus)).map(a => a.id);
  const partRows = wuLiveIds.length
    ? await rows(env, `SELECT assignment, R, state, seconds, nodes, updated FROM progress
                       WHERE assignment IN (SELECT value FROM json_each(?)) ORDER BY R`, JSON.stringify(wuLiveIds))
    : [];
  const partsOfId = new Map();
  for (const p of partRows) {
    if (!partsOfId.has(p.assignment)) partsOfId.set(p.assignment, {});
    partsOfId.get(p.assignment)[p.R] = { state: p.state, seconds: p.seconds, nodes: p.nodes, since: p.updated };
  }

  const combined = [
    ...liveRows,
    ...recentRows.map(r => ({
      ...r, deadline: null, vms_done: 0, nodes_done: 0, cpu_secs: 0,
    })),
  ].sort((a, b) => String(b.created || '').localeCompare(String(a.created || '')));

  const out = combined.map(a => ({
    id: a.id, owner: a.repo.split('/')[0], repo: a.repo, campaign: a.campaign, run_id: a.run_id || null,
    wus: JSON.parse(a.wus), state: a.state, created: a.created, deadline: a.deadline, finished: a.finished || null,
    vms_done: a.vms_done || 0, tasks_done: a.tasks_done || 0, nodes_done: a.nodes_done || 0, cpu_secs: a.cpu_secs || 0,
    parts: partsOfId.get(a.id) || {}, jobs: { queued: 0, in_progress: 0, completed: 0 },
  }));
  const events = await getEvents(env, 40, set);

  let campaign = null, progressTotals = null, leaderboard = [];
  try {
    const s = await getJson(campaignUrls(env, set).statusUrl, env);
    campaign = s.campaign || null;
    progressTotals = { n_wus: s.n_wus, accepted: s.accepted, mode: s.mode || 'wu', total_tasks: s.total_tasks || null };
    leaderboard = buildLeaderboard(s, liveRows);
  } catch { /* the page shows progress from its own copy of status.json */ }
  const info = await campaignInfo(env, set);
  const live = out.filter(a => LIVE.includes(a.state));
  const count = st => out.reduce((n, a) => n + Object.values(a.parts).filter(p => p.state === st).length, 0);
  return {
    campaign,
    info,
    forks: forks.map(f => ({ owner: f.owner, repo: f.repo, state: f.state, need: needOf(f) })),
    assignments: out,
    leaderboard,
    events,
    totals: {
      forks: forks.length,
      active_forks: forks.filter(f => f.state === 'active').length,
      live_assignments: live.length,
      parts_running: live.reduce((n, a) => n + Object.values(a.parts).filter(p => p.state === 'running').length, 0),
      parts_done: count('done'),
      campaign: progressTotals,
      ...(await pace(env, progressTotals, allRecent)),
      every_min: Math.max(5, Number(set.interval_min) || DEFAULT_INTERVAL_MIN),
      paused: set.paused === '1',
    },
  };
}

export async function badge(env, owner) {
  const url = campaignUrls(env, await getSettings(env)).statusUrl;
  const t = now(env);
  if (!creditMemo || creditMemo.url !== url || t - creditMemo.t > 600 * 1000) {
    let data = {};
    try { data = await getJson(url, env); } catch { /* shown as 0 */ }
    creditMemo = { t, url, credit: data.credit || {}, mode: data.mode || 'wu' };
  }
  const key = Object.keys(creditMemo.credit).find(k => k.toLowerCase() === owner.toLowerCase());
  const n = key ? Number(creditMemo.credit[key]) || 0 : 0;
  const unit = creditMemo.mode === 'range' ? (n === 1 ? 'task' : 'tasks') : (n === 1 ? 'work unit' : 'work units');
  const left = 'PanDMONium', right = `${n.toLocaleString()} ${unit}`;
  const w = s2 => 10 + Math.round(s2.length * 6.6);
  const lw = w(left), rw = w(right);
  const svg = `<svg xmlns="http://www.w3.org/2000/svg" width="${lw + rw}" height="20" role="img" aria-label="${left}: ${right}">`
    + `<title>${left}: ${right}</title><rect width="${lw}" height="20" fill="#333"/><rect x="${lw}" width="${rw}" height="20" fill="#0072b2"/>`
    + `<g fill="#fff" font-family="Verdana,DejaVu Sans,sans-serif" font-size="11" text-anchor="middle">`
    + `<text x="${lw / 2}" y="14">${left}</text><text x="${lw + rw / 2}" y="14">${right}</text></g></svg>`;
  return new Response(svg, { status: 200, headers: { ...CORS, 'Content-Type': 'image/svg+xml', 'Cache-Control': 'public, max-age=3600' } });
}

export async function cachedStatus(request, env, ctx) {
  const t = now(env);
  const headers = { ...CORS, 'Cache-Control': `public, max-age=${STATUS_CACHE_S}, s-maxage=120, stale-while-revalidate=600` };
  if (statusMemo && statusMemo.db === env.DB && t - statusMemo.t < STATUS_CACHE_S * 1000) {
    return new Response(statusMemo.body, { status: 200, headers: { 'Content-Type': 'application/json', ...headers } });
  }
  const cache = globalThis.caches?.default;
  const key = new Request(new URL('/status', request.url).toString());
  if (cache) { try { const hit = await cache.match(key); if (hit) return hit; } catch { /* no cache */ } }
  const body = JSON.stringify(await status(env));
  statusMemo = { t, db: env.DB, body };
  const res = new Response(body, { status: 200, headers: { 'Content-Type': 'application/json', ...headers } });
  if (cache) {
    const put = Promise.resolve().then(() => cache.put(key, res.clone())).catch(() => {});
    if (ctx?.waitUntil) ctx.waitUntil(put); else await put;
  }
  return res;
}
