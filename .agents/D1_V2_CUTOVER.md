# PanDMONium D1 v2 Zero-Downtime Cutover Runbook (Issue #9)

## Why D1 v2?
Cloudflare D1 Free enforces hard daily caps (**5M rows read/day**, **100k rows written/day**, **50 queries/invocation**).
In D1 v1, finished rows accumulated indefinitely in `assignments`, causing linear scans across `scheduler.mjs`, `status.mjs`, `admin/state.mjs`, `prune()`, and `log()`.

D1 v2 enforces a **strictly bounded hot working set** independent of campaign duration:
- `forks` ($\le F$ rows): absorbs `last_dispatched`, `fail_24h`, `fail_window`, `backoff_until`, `backoff_tries`, `max_jobs`, and the 6 `ewma_*` columns.
- `active_runs` ($\le F$ rows, `UNIQUE(repo)`): holds live runs only (`dispatched`, `running`, `collecting`), absorbing `collecting` (`collect_dispatched`, `collect_attempts`). Single secondary index: `idx_active_run_id`.
- `recent_runs` ($\le 100$ rows, 0 secondary indexes): rolling history trimmed atomically on every run completion (`ORDER BY seq DESC LIMIT N` walks the PK B-tree in $N$ reads).
- `kv` (~15 rows): holds operator settings, `events_ring` (50-item JSON ring buffer: 1 read + 1 write), `accepted_ranges:<camp>`, and `accepted_wus:<camp>`.
- **Zero runtime DDL** (`ensureIndexes()` removed), **zero `last_webhook` writes**, **0 D1 writes on idle no-op cron ticks**, **`MAX_DISPATCH_PER_PASS = 10`** batched dispatch, and **60s visibility-aware `/admin` polling**.

Permanent proof history lives exclusively on GitHub (`vol/ledger`), so D1 is a disposable schedule.

---

## Step-by-Step Zero-Downtime Cutover

### 1. Pre-Cutover (GitHub App)
1. Open **GitHub App settings → Permissions & events → Subscribe to events**.
2. **Untick `Workflow job`** (cuts webhook volume by ~97%).
3. Keep `Workflow run`, `Installation`, `Installation repositories`, and `Push` ticked.

### 2. Drain In-Flight Fleet Cleanly
1. Open `/admin` and click **Pause scheduler** (this stops new dispatches while letting running fork sprints finish and collect normally).
2. Wait until **Live assignments** drops to `0` (or let `vol-collect` finish any collecting runs).
3. *(Optional)* Export a quick snapshot of `forks` and `settings` for safety:
   ```bash
   cd research/exact/volunteer/controller
   npx wrangler d1 execute pandmonium --remote --command "SELECT installation_id, repo, owner, state, budget_runs_per_day, suspended_reason, created, default_branch, updated, ewma_campaign, ewma_tasks_ch, ewma_mnodes_cs, ewma_cv, ewma_eff, ewma_samples FROM forks;" --json > /tmp/forks_v1_backup.json
   npx wrangler d1 execute pandmonium --remote --command "SELECT k, v FROM settings;" --json > /tmp/settings_v1_backup.json
   ```

### 3. Migrate D1 Schema to v2 (Preserving `forks` & Active `kv` Settings)
Run the following migration against the remote D1 database (via `npx wrangler d1 execute pandmonium --remote --file=...` or the Cloudflare D1 Console):

```sql
-- 1. Create v2 tables (kv, active_runs, recent_runs)
CREATE TABLE IF NOT EXISTS kv (
  k TEXT PRIMARY KEY,
  v TEXT NOT NULL
);

-- Copy active operator settings & CDN-lag guards from v1 `settings` -> v2 `kv`
INSERT OR REPLACE INTO kv (k, v)
SELECT k, v FROM settings
WHERE k IN ('campaign', 'paused', 'interval_min', 'target_run_minutes', 'max_parts_per_run', 'assignment_wus', 'deadline_hours', 'last_pass')
   OR k LIKE 'accepted_ranges:%'
   OR k LIKE 'done_alerted:%'
   OR k LIKE 'conflicts_seen:%';

-- 2. Add new pacing/backoff columns to existing `forks` table (preserves all registered forks + EWMA!)
ALTER TABLE forks ADD COLUMN last_dispatched TEXT;
ALTER TABLE forks ADD COLUMN fail_24h INTEGER DEFAULT 0;
ALTER TABLE forks ADD COLUMN fail_window TEXT;
ALTER TABLE forks ADD COLUMN backoff_until TEXT;
ALTER TABLE forks ADD COLUMN backoff_tries INTEGER DEFAULT 0;
ALTER TABLE forks ADD COLUMN max_jobs INTEGER DEFAULT 20;

-- 3. Drop legacy unbounded v1 tables & indexes
DROP TABLE IF EXISTS jobs;
DROP TABLE IF EXISTS accepted;
DROP TABLE IF EXISTS collecting;
DROP TABLE IF EXISTS events;
DROP TABLE IF EXISTS assignments;
DROP TABLE IF EXISTS settings;
```

Then apply `schema.sql` cleanly to create `active_runs`, `idx_active_run_id`, and `recent_runs`:
```bash
cd research/exact/volunteer/controller
npx wrangler d1 execute pandmonium --remote --file=schema.sql
```

### 4. Deploy the v2 Worker
```bash
cd research/exact/volunteer/controller
node bundle.mjs
npx wrangler deploy
```
Confirm `wrangler.toml` cron trigger is set to `*/15 * * * *`.

### 5. Post-Cutover Verification
1. Open `/admin` and run **Setup check** — verify **Database tables** reports `4 tables` (`forks`, `active_runs`, `recent_runs`, `kv`) with zero failures.
2. Click **Resume scheduler** (or **Dispatch idle forks**) and verify forks pick up range slices cleanly.
3. After 1–2 hours, check **Cloudflare Dashboard → D1 → pandmonium → Metrics → Row Metrics**:
   - Confirm daily reads and writes are `< 2%` of Free Tier caps.
   - Confirm idle cron ticks produce **0 D1 writes**.

---

## Rollback Plan
Because `vol/ledger` holds 100% of verified campaign progress, rollback only requires:
1. Checking out the previous Worker commit and running `npx wrangler deploy`.
2. Re-applying v1 `schema.sql` and restoring `forks` / `settings` from `/tmp/*_v1_backup.json` (or letting forks re-register via webhook).
