#!/usr/bin/env python3
"""Establish CompCert (lean/Len52/Cert.lean) from the logs of the proof runs, and run the cross-checks.

CompCert holds iff checkPart n r = true for every n in `lengths` and r < parts(n) (compCert_of_checks).
A proof run is one execution of `checkpart n r` (CheckMain.lean), which evaluates exactly that Boolean.
For every (n, r) this script requires a log out/lean/parts/n{n}_check.part{r}_{M}.log and output .txt with
  * status=0 (exit status of checkpart, which is 0 iff the Boolean is true),
  * the last line of the output  "RESULT n=n r=r m=M nodes=X words=K ok=true",
  * exactly K word lines before it, and sha256 of the output equal to the logged txtsha,
  * provenance, of one of two kinds:
    - GitHub (third-party record): the committed .log is byte-identical to the block the job printed
      (`cat lparts/*.log`) in an archived job log (out/lean/gha_runs/, see gha_archive.py) of a successful
      job of a run of the enumeration workflow whose conclusion is success. The run's head commit has every
      source file of the executable (SOURCES below) byte-identical to the current one, and it is the logged
      commit. Its workflow file is identical, as a whole, to the frozen one (runs made before the files were moved,
      which used .github/workflows/lean-enum.yml) or to the current one (.github/workflows/run-enum.yml), and
      the commit tracks no .lake directory.
    - local (author's record only): the logged source hash (scripts/run_local.sh) equals the hash of the
      current sources, and the logged binary hash is one that a GitHub job of the kind above attested.
    The output reports how many parts rest on each kind.
Cross-checks (not part of the proof):
  (a) the union of the words equals the union produced by the C++ program in cross-check mode, and by the
      earlier `search` runs, where those are complete; for unsplit runs the node counts are equal;
  (b) an independent Python colouring count (scripts/projections.py) gives exactly 7 colourings;
  (c) an independent Python implementation of Survive (scripts/survive.py, written by the
      referee from Spec.lean alone) accepts every output word.
The colouring count (b) is checked along every direction of DIRS that gives a regular diagram.

The archived job logs (data/gha_runs/) are copies, not signed attestations. They can be compared with
GitHub only while GitHub keeps the logs (90 days by default).

usage: verify_comp.py [--write]
By default nothing is changed: the result is compared with data/COMPCERT.txt and data/all_words.txt.
With --write the two files are rewritten.  Exit status 0 means HOLDS and (without --write) files unchanged."""
import glob, gzip, hashlib, json, os, re, subprocess, sys
HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(HERE)
DATA = os.path.join(REPO, "data")
sys.path.insert(0, HERE)
from projections import colorings
import survive as SV

# the first commit of archive/len52-v2: the files as they were when the computation ran
FROZEN = "1539f8c09f6c56bf29a4f9295085eb996e4058a6"

# A shallow clone lacks the commits of the GitHub runs, so every GitHub-attested part would be rejected.
if subprocess.run(["git", "-C", REPO, "rev-parse", "--is-shallow-repository"], capture_output=True,
                  text=True).stdout.strip() == "true":
    print("WARNING: this is a shallow clone, so the commits of the GitHub runs are missing and every part "
          "will be rejected. Run `git fetch --unshallow` first.", file=sys.stderr)

LENGTHS = [4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34]
def parts(n): return {34: 1024, 32: 256, 30: 64, 28: 2}.get(n, 1)      # = Len52.parts
# current path -> path at the commits of the runs made before the files were moved
SOURCES = {
    **{f"lean/len52/Len52/{x}.lean": f"research/exact/lean/Len52/{x}.lean"
       for x in ("Spec", "Diagram", "Search", "Coloring", "Cert")},
    **{f"lean/len52/{x}": f"research/exact/lean/{x}"
       for x in ("CheckMain.lean", "lakefile.toml", "lean-toolchain", "lake-manifest.json")},
}
# the files that the source hash of scripts/run_local.sh covers
HASHED = [p for p in SOURCES if not p.endswith("lake-manifest.json")]
DIRS = [(7, 13, 31), (-28, -45, 32), (1, -19, 40), (11, -37, 12), (5, 17, 23), (-3, 29, 19)]

def src_hash(paths):
    """the source hash written by scripts/run_local.sh: sha256 over the lines (path, sha256(content))"""
    h = "".join(f"{p}\n{hashlib.sha256(open(os.path.join(REPO, p), 'rb').read()).hexdigest()}\n" for p in paths)
    return hashlib.sha256(h.encode()).hexdigest()

OLD_WF = ".github/workflows/lean-enum.yml"
NEW_WF = ".github/workflows/run-enum.yml"
def has_build_products(commit):
    """whether the commit tracks a .lake directory, which `lake build` could reuse instead of the sources"""
    r = subprocess.run(["git", "-C", REPO, "ls-tree", "-r", "--name-only", commit], capture_output=True, text=True)
    return r.returncode != 0 or any(".lake" in p.split("/") for p in r.stdout.splitlines())

def load_evidence():
    """(n, r, M) -> [(run id, job id, head sha, printed log block)] from the archived job logs of lean-enum runs"""
    ev = {}
    for d in sorted(glob.glob(os.path.join(DATA, "gha_runs/*/run.json"))):
        d = os.path.dirname(d); run = json.load(open(os.path.join(d, "run.json")))
        if run.get("path") not in (OLD_WF, NEW_WF) or run.get("conclusion") != "success": continue
        jobs = {j["id"]: j for j in json.load(open(os.path.join(d, "jobs.json")))}
        for f in glob.glob(os.path.join(d, "logs", "*.log.gz")):
            job = jobs.get(int(os.path.basename(f).split(".")[0]))
            if not job or job["conclusion"] != "success" or job["head_sha"] != run["head_sha"]: continue
            L = [re.sub(r"^\ufeff?\S+ ", "", l) for l in gzip.decompress(open(f, "rb").read()).decode("utf-8", "replace").splitlines()]
            for k in range(len(L) - 2):
                m = re.fullmatch(r"RESULT n=(\d+) r=(\d+) m=(\d+) nodes=\d+ words=\d+ ok=\w+", L[k])
                if m and L[k + 1].startswith("status=") and L[k + 2].startswith("seconds="):
                    key = tuple(int(x) for x in m.groups())
                    ev.setdefault(key, []).append((str(run["id"]), job["id"], run["head_sha"], "\n".join(L[k:k + 3]) + "\n"))
    return ev

def git_show(commit, path):
    r = subprocess.run(["git", "-C", REPO, "show", f"{commit}:{path}"], capture_output=True)
    return r.stdout if r.returncode == 0 else None

def main():
    if sys.argv[1:] not in ([], ["--write"]): sys.exit("usage: verify_comp.py [--write]")
    write = sys.argv[1:] == ["--write"]
    cur = {p: open(os.path.join(REPO, p), "rb").read() for p in SOURCES}
    cur_src = src_hash(HASHED)
    runs = set(); third = author = 0
    evidence = load_evidence()
    frozen_wf = git_show(FROZEN, OLD_WF)
    cur_wf = open(os.path.join(REPO, NEW_WF), "rb").read()
    assert frozen_wf, "cannot read the frozen workflow (shallow clone?)"
    wf_ok = {}
    def workflow_ok(c):
        if c not in wf_ok:
            new = git_show(c, NEW_WF)
            same = new == cur_wf if new is not None else git_show(c, OLD_WF) == frozen_wf
            wf_ok[c] = same and not has_build_products(c)
        return wf_ok[c]
    commit_ok = {}
    def same_sources(c):
        if c not in commit_ok:
            def at(p):
                b = git_show(c, p)
                return git_show(c, SOURCES[p]) if b is None else b
            commit_ok[c] = all(at(p) == cur[p] for p in SOURCES)
        return commit_ok[c]
    # binaries that a job of an accepted commit and workflow reported (only these attest a local run)
    gh_bins = set()
    for blocks in evidence.values():
        for _, _, head, blk in blocks:
            bm = re.search(r"binsha=(\w+)", blk)
            if bm and same_sources(head) and workflow_ok(head): gh_bins.add(bm.group(1))
    out = []; ok = True; allwords = []
    for n in LENGTHS:
        M = parts(n); words = set(); bad = []; nodes1 = None; count = 0
        for r in range(M):
            b = os.path.join(DATA, f"parts/n{n}_check.part{r}_{M}")
            try:
                log = open(b + ".log").read(); raw = open(b + ".txt", "rb").read()
            except FileNotFoundError:
                bad.append((r, "missing")); continue
            lines = raw.decode().splitlines()
            m = re.search(r"status=(\d+) binsha=(\w+) txtsha=(\w+)", log)
            c = re.search(r"seconds=\d+ .*commit=(\w+)", log)
            res = re.fullmatch(r"RESULT n=(\d+) r=(\d+) m=(\d+) nodes=(\d+) words=(\d+) ok=(\w+)",
                               lines[-1] if lines else "")
            why = None
            if not m or not c: why = "log incomplete"
            elif m.group(1) != "0": why = f"status {m.group(1)}"
            elif m.group(3) != hashlib.sha256(raw).hexdigest(): why = "output sha mismatch"
            elif not res: why = "no RESULT line"
            elif (int(res.group(1)), int(res.group(2)), int(res.group(3))) != (n, r, M): why = "RESULT for another part"
            elif res.group(6) != "true": why = "ok=false"
            elif int(res.group(5)) != len(lines) - 1: why = "word count mismatch"
            elif "host=github-actions" in log:
                # a third-party record: the block the job printed, in GitHub's own job log
                hits = [e for e in evidence.get((n, r, M), []) if e[3] == log]
                good = [e for e in hits if e[2] == c.group(1) and same_sources(e[2]) and workflow_ok(e[2])]
                if not hits: why = "no identical block in the archived GitHub job logs"
                elif not good: why = "GitHub run at a commit with other sources or another workflow (or the commit is missing: shallow clone?)"
                else: runs.add(good[0][0]); third += 1
            else:
                sm = re.search(r"src=(\w+)", log)
                if not sm or sm.group(1) != cur_src: why = "local run: source hash missing or different"
                elif m.group(2) not in gh_bins: why = "local run: binary not attested by a GitHub job"
                else: author += 1
            if why: bad.append((r, why)); continue
            words |= set(lines[:-1]); count += len(lines) - 1
            if M == 1: nodes1 = int(res.group(4))
        line = f"n={n} parts={M} accepted={M - len(bad)} words={len(words)}"
        if nodes1 is not None: line += f" nodes={nodes1}"
        if count != len(words):
            ok = False
            line += f" DUPLICATES ({count} word lines)"
        if bad:
            ok = False
            line += " REJECTED " + "; ".join(f"{r}:{why}" for r, why in bad[:8]) + (" ..." if len(bad) > 8 else "")
        # cross-check (a)
        for eng in ("cpp", "lean"):
            Ms = {int(re.search(r"_(\d+)\.log$", f).group(1))
                  for f in glob.glob(os.path.join(DATA, f"parts/n{n}_{eng}.part*_*.log"))}
            for Mc in sorted(Ms):
                fs = [os.path.join(DATA, f"parts/n{n}_{eng}.part{r}_{Mc}") for r in range(Mc)]
                if all(os.path.exists(f + ".txt") and os.path.exists(f + ".log")
                       and "seconds=" in open(f + ".log").read() for f in fs):
                    cw = {w.strip() for f in fs for w in open(f + ".txt") if w.strip()}
                    line += f" | {eng}(M={Mc}): words {'SAME' if cw == words else 'DIFFERENT'}"
                    if Mc == 1 and nodes1 is not None:
                        cn = int(re.search(r"nodes=(\d+)", open(fs[0] + ".log").read()).group(1))
                        line += f", nodes {'SAME' if cn == nodes1 else 'DIFFERENT'}"
                else:
                    done = sum(1 for f in fs if os.path.exists(f + ".log") and "seconds=" in open(f + ".log").read())
                    line += f" | {eng}(M={Mc}): {done}/{Mc} parts"
        out.append(line); allwords += sorted(words)
    out.append(f"GitHub Actions runs that produced accepted parts: {' '.join(sorted(runs)) or 'none'}")
    out.append(f"provenance: {third} parts by archived GitHub job logs, {author} by local logs only")
    out.append(f"COMPCERT (all checkPart n r = true, by the logs above): {'HOLDS' if ok else 'NOT ESTABLISHED'}")
    # cross-checks (b), (c)
    LET = {c: i for i, c in enumerate("ewnsud")}
    def all_seven(w):
        counts = [x for D in DIRS if (x := colorings(w, D)) is not None]
        return bool(counts) and all(x == 7 for x in counts)
    nb = sum(1 for w in allwords if not all_seven(w))
    ns = sum(1 for w in allwords if not SV.survive([LET[c] for c in w]))
    out.append(f"cross-check (b) python colourings: {len(allwords) - nb} of {len(allwords)} words have exactly 7 "
               "along every regular direction")
    out.append(f"cross-check (c) independent Survive checker: {len(allwords) - ns} of {len(allwords)} words accepted")
    print("\n".join(out))
    if any("DIFFERENT" in x for x in out) or nb or ns: ok = False
    results = {"all_words.txt": "".join(w + "\n" for w in allwords), "COMPCERT.txt": "\n".join(out) + "\n"}
    for name, text in results.items():
        path = os.path.join(DATA, name)
        if write:
            open(path, "w").write(text)
        elif not os.path.exists(path) or open(path).read() != text:
            ok = False
            print(f"data/{name} differs from the result of this check (use --write to rewrite it)", file=sys.stderr)
    sys.exit(0 if ok else 1)

if __name__ == "__main__":
    main()
