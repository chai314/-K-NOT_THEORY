-- PanDMONium D1 Schema v2 — Strictly Bounded Hot Working Set (FORKS.md, section 6.2).
-- The controller's state is a disposable schedule; `vol/ledger` on GitHub is the permanent record.
-- Every table here has a hard upper bound independent of campaign duration.

-- One row per volunteer fork with the App installed on it (<= F rows).
-- state: active, paused, owner_paused, needs_sync, suspended, removed.
CREATE TABLE IF NOT EXISTS forks (
  installation_id INTEGER PRIMARY KEY,
  repo TEXT UNIQUE,
  owner TEXT,
  state TEXT,
  budget_runs_per_day INTEGER DEFAULT 0, -- 0 = unlimited
  suspended_reason TEXT,
  created TEXT,
  default_branch TEXT DEFAULT 'main',    -- the branch the workflow is started on
  updated TEXT,                          -- last change of state (a paused fork is tried again after 6 hours)
  last_dispatched TEXT,                  -- ISO timestamp of last dispatch (replaces MAX(created) scan)
  fail_24h INTEGER DEFAULT 0,            -- rolling 24h failure count
  fail_window TEXT,                      -- ISO timestamp of 24h failure window start
  backoff_until TEXT,                    -- ISO timestamp for transient 429/5xx exponential backoff
  backoff_tries INTEGER DEFAULT 0,       -- consecutive transient dispatch errors
  max_jobs INTEGER DEFAULT 20,           -- fork concurrency cap
  ewma_campaign TEXT,                    -- campaign id for ewma_tasks_ch / ewma_samples
  ewma_tasks_ch REAL,                    -- per-fork EWMA tasks / core-hour on ewma_campaign
  ewma_mnodes_cs REAL,                   -- campaign-invariant hardware speed (Mnodes / core-sec)
  ewma_cv REAL,                          -- within-sprint VM-to-VM speed CV [0.03, 0.35]
  ewma_eff REAL,                         -- effective compute uptime fraction [0.50, 0.98]
  ewma_samples INTEGER DEFAULT 0         -- completed sprints on ewma_campaign
);

-- Hot in-flight runs ONLY (strictly <= active forks F; absorbs `collecting`).
-- UNIQUE(repo) enforces at most one live assignment per fork at the database level.
-- state: dispatched, running, collecting.
CREATE TABLE IF NOT EXISTS active_runs (
  id TEXT PRIMARY KEY,                   -- random 128-bit hex string
  campaign TEXT NOT NULL,
  repo TEXT NOT NULL UNIQUE,
  wus TEXT NOT NULL,                     -- JSON list of work units or range tokens ("lo:hi")
  state TEXT NOT NULL,                   -- dispatched | running | collecting
  created TEXT NOT NULL,
  deadline TEXT,
  run_id INTEGER,
  attempts INTEGER DEFAULT 1,
  collect_dispatched TEXT,               -- ISO timestamp when queued or last vol-collect dispatched
  collect_attempts INTEGER DEFAULT 0,    -- 0 = queued for collect, 1..3 = vol-collect dispatches
  requests INTEGER DEFAULT 0,            -- progress calls so far (limit 5000)
  vms_done INTEGER DEFAULT 0,            -- range-mode atomic counter: completed VMs
  tasks_done INTEGER DEFAULT 0,          -- range-mode atomic counter: completed tasks
  nodes_done INTEGER DEFAULT 0,          -- range-mode atomic counter: total nodes
  cpu_secs INTEGER DEFAULT 0             -- range-mode atomic counter: total elapsed seconds
);
CREATE INDEX IF NOT EXISTS idx_active_run_id ON active_runs(run_id);

-- Strict 100-row rolling history for UI display & 24h pace (0 secondary indexes).
-- `ORDER BY seq DESC LIMIT N` walks the INTEGER PRIMARY KEY B-tree in N reads forever.
CREATE TABLE IF NOT EXISTS recent_runs (
  seq INTEGER PRIMARY KEY AUTOINCREMENT,
  id TEXT NOT NULL,
  campaign TEXT NOT NULL,
  repo TEXT NOT NULL,
  wus TEXT NOT NULL,
  state TEXT NOT NULL,                   -- done | failed | expired
  outcome TEXT,                          -- JSON, set when the collector has answered
  run_id INTEGER,
  tasks_done INTEGER DEFAULT 0,
  created TEXT NOT NULL,
  finished TEXT NOT NULL
);

-- Compact KV store (~15 rows):
--   campaign, paused, interval_min, target_run_minutes, max_parts_per_run, assignment_wus,
--   deadline_hours, last_pass, pending_ci, done_alerted:<camp>, conflicts_seen:<camp>,
--   events_ring (JSON array of last 50 events — 1 read / 1 write!),
--   accepted_ranges:<camp> (JSON merged intervals covering raw.githubusercontent CDN lag),
--   accepted_wus:<camp> (JSON array of accepted WUs for legacy WU mode CDN lag).
CREATE TABLE IF NOT EXISTS kv (
  k TEXT PRIMARY KEY,
  v TEXT NOT NULL
);

-- Legacy WU-mode auxiliary tables (0 rows, 0 queries, 0 secondary indexes in range mode).
-- Bounded strictly by live WU-mode assignments; deleted atomically when an assignment ends.
CREATE TABLE IF NOT EXISTS live_wus (
  campaign TEXT,
  wu INTEGER,
  assignment TEXT,
  PRIMARY KEY (campaign, wu)
);

CREATE TABLE IF NOT EXISTS progress (
  assignment TEXT,
  R INTEGER,
  state TEXT,
  seconds REAL,
  nodes INTEGER,
  updated TEXT,
  PRIMARY KEY (assignment, R)
);
