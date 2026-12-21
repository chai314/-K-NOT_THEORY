#!/usr/bin/env python3
"""Reproduction of GitHub Actions proof parts (review round 2, R2-3).

For a random sample of accepted GitHub parts (engine check), re-run `checkpart n r` locally (built from the
current, committed sources) and compare the SHA-256 of the output with the logged one; checkpart's output is
deterministic.  Appends results to data/REPRO.txt.  (The GitHub run records are archived by
scripts/gha_archive.py.)
usage: scripts/repro.py SAMPLE_SIZE [SEED]
checkpart is always built from the sources first (needs lake). Only parts of the two accepted runs are
sampled. Exit status 1 if a run fails or an output differs."""
import glob, gzip, hashlib, json, os, random, re, subprocess, sys
REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DATA = os.path.join(REPO, "data")
LEAN = os.path.join(REPO, "lean/len52")
BIN = os.path.join(LEAN, ".lake/build/bin/checkpart")
ACCEPTED = ("43948984432", "43949045919")

def accepted_blocks():
    """the log blocks printed by the jobs of the accepted runs"""
    out = []
    for run in ACCEPTED:
        for f in glob.glob(os.path.join(DATA, f"gha_runs/{run}/logs/*.log.gz")):
            t = gzip.decompress(open(f, "rb").read()).decode("utf-8", "replace")
            out.append("\n".join(re.sub(r"^\ufeff?\S+ ", "", x) for x in t.splitlines()))
    return "\n".join(out)

def main():
    k = int(sys.argv[1]); seed = int(sys.argv[2]) if len(sys.argv) > 2 else 2026
    subprocess.run(["lake", "clean"], cwd=LEAN, check=True)
    subprocess.run(["lake", "build", "checkpart"], cwd=LEAN, check=True)
    printed = accepted_blocks()
    gh = []
    for f in glob.glob(os.path.join(DATA, "parts/n*_check.part*_*.log")):
        log = open(f).read()
        txtsha = re.search(r"txtsha=(\w+)", log).group(1)
        if "host=github-actions" in log and "status=0" in log and f"txtsha={txtsha}" in printed:
            g = re.search(r"n(\d+)_check\.part(\d+)_(\d+)\.log$", f)
            gh.append((int(g.group(1)), int(g.group(2)), int(g.group(3)), f, txtsha))
    random.seed(seed); sample = random.sample(sorted(gh), min(k, len(gh)))
    def rerun(item):
        n, r, M, f, sha = item
        p = subprocess.run([BIN, str(n), str(r)], capture_output=True)
        mine = hashlib.sha256(p.stdout).hexdigest()
        verdict = f"FAILED status {p.returncode}" if p.returncode else "IDENTICAL" if mine == sha else "DIFFERENT"
        line = f"n={n} r={r} m={M} logged={sha[:16]} rerun={mine[:16]} {verdict}"
        print(line, flush=True)
        return line
    from concurrent.futures import ThreadPoolExecutor
    with ThreadPoolExecutor(max_workers=os.cpu_count() or 1) as ex:
        lines = list(ex.map(rerun, sample))
    # GitHub run metadata and job logs are archived by scripts/gha_archive.py
    with open(os.path.join(EX, "data/REPRO.txt"), "a") as fo:
        fo.write(f"# sample of {len(sample)} GitHub parts (seed {seed}), re-run with checkpart built from {subprocess.run(['git','-C',REPO,'rev-parse','HEAD'],capture_output=True,text=True).stdout.strip()}\n")
        fo.write("\n".join(lines) + "\n")
    sys.exit(0 if all(x.endswith("IDENTICAL") for x in lines) else 1)

if __name__ == "__main__":
    main()
