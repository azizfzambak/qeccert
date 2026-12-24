"""Check everything that can be checked without the hardware data, with one command.

    python scripts/verify.py [--quick] [--record]

1. builds the Lean proofs, which includes the audit of axioms and of replaced code, and the checker,
2. builds the certificate generator,
3. runs all tests and lists the skipped ones with their reasons,
4. repeats the small-case checks of the theory and compares their output with results/regions/theory.json,
5. writes all tables and numbers of both papers again from the raw results and compares them with the committed ones,
6. checks that both papers use exactly the numbers and tables that exist, and that the Lean names they quote exist.

`--quick` leaves out step 4, `--record` writes the file of step 4 instead of comparing. The exit code is 0 only if nothing failed. Parts that were
skipped, for example because certifier/pm_duals was not built, are listed at the end. The raw results themselves are not computed again; that takes
hours and the hardware data (scripts/reproduce.sh and reproduce_more.sh).
"""
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
EXE = ".exe" if sys.platform == "win32" else ""
PM_DUALS = ROOT / f"certifier/pm_duals{EXE}"
RECORD = ROOT / "results/regions/theory.json"
PM = "certifier/pm_duals is not built, see scripts/build_pm_duals.sh"

# name: (command, lines to keep, needs pm_duals)
THEORY = {
    **{f"audit {k} {n} {i}": (["{audit}", k, n, i], "", False) for k, n, i in
       (("one", "4", "6"), ("one", "5", "4"), ("one", "6", "3"), ("arc", "4", "6"), ("arc", "5", "2"), ("arc", "5", "3"))},
    "few": (["theory/audit.py", "few", "150", "1"], "", False),
    "bends": (["theory/audit.py", "bends", "150", "2"], "", False),
    "planar": (["theory/audit.py", "planar", "400", "3"], "", False),
    "critical arc": (["theory/critical_arc.py"], "", False),
    "critical arc at the boundary": (["theory/critical_arc_boundary.py"], "", False),
    "one detector": (["theory/one_detector.py", "1500", "5"], "", False),
    "rerouting chain": (["python/reroute.py", "16"], "", False),
    "tree chain": (["theory/chain.py", "10"], "", True),
    "generator on boxes": (["-m", "pytest", "-q", "-s", "tests/test_branch.py::test_generator_settles_every_decision"], "{", True),
    "generator on sets": (["-m", "pytest", "-q", "-s", "tests/test_span.py"], "{", True),
}
NOT_OURS = {"Matching.from_detector_error_model", "implemented_by"}      # names from PyMatching and Lean that the papers quote
failed, skipped = [], []


def say(ok, what, detail=""):
    print(f"{'ok     ' if ok else 'FAILED '} {what}{': ' + detail if detail else ''}", flush=True)
    if not ok:
        failed.append(what)
    return ok


def skip(what, why):
    print(f"skipped {what}: {why}", flush=True)
    skipped.append(f"{what}: {why}")


def run(cmd, cwd=ROOT):
    """Exit code and output. A missing program counts as a failure."""
    env = dict(os.environ, OPENBLAS_NUM_THREADS="1", PYTHONIOENCODING="utf-8")
    try:
        p = subprocess.run([str(c) for c in cmd], cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    except FileNotFoundError as e:
        return 127, str(e)
    return p.returncode, p.stdout.decode("utf-8", "replace").replace("\r\n", "\n")


def tail(text, n=15):
    return "\n" + "\n".join(text.strip().splitlines()[-n:])


def lean():
    t = time.time()
    code, out = run([shutil.which("lake") or "lake", "build"], ROOT / "lean")
    sorry = "declaration uses" in out and "sorry" in out
    say(code == 0 and not sorry, "Lean proofs, audit and checker", f"{time.time() - t:.0f} s" if code == 0 else tail(out))


def compiler():
    cxx = os.environ.get("CXX") or shutil.which("g++") or shutil.which("clang++") or "g++"
    code, out = run([cxx, "-O2", "-std=c++20", "-Wall", "-o", ROOT / f"certifier/certify{EXE}", "certifier/certify.cpp"])
    say(code == 0, "certificate generator", "" if code == 0 else tail(out))
    if not PM_DUALS.exists():
        skip("generator with PyMatching's own duals", PM)
    return cxx


def tests():
    """All tests, one process per file."""
    t = time.time()
    files = sorted((ROOT / "tests").glob("test_*.py"))
    with ThreadPoolExecutor(max(1, (os.cpu_count() or 2) - 1)) as pool:
        results = list(pool.map(lambda f: run([sys.executable, "-m", "pytest", "-q", "-rs", "-p", "no:cacheprovider", f]), files))
    for f, (code, out) in zip(files, results):
        lines = out.strip().splitlines()
        say(code == 0, f.name, lines[-1].strip("= ") if code == 0 else tail(out, 60))
        for line in lines:
            if line.startswith("SKIPPED"):
                skip(f"test in {f.name}", line[8:])
    print(f"        tests took {time.time() - t:.0f} s")


def theory(cxx, record):
    old = json.loads(RECORD.read_text(encoding="utf-8")) if RECORD.exists() else {}
    new = {}
    with tempfile.TemporaryDirectory() as t:
        audit = Path(t) / f"audit{EXE}"
        code, out = run([cxx, "-O2", "-std=c++20", "-o", audit, "theory/audit.cpp"])
        if not say(code == 0, "exhaustive audit program", "" if code == 0 else tail(out)):
            return
        jobs = {}
        with ThreadPoolExecutor(max(1, (os.cpu_count() or 2) - 1)) as pool:
            for name, (cmd, keep, pm) in THEORY.items():
                if pm and not PM_DUALS.exists():
                    skip(f"small cases, {name}", PM)
                    continue
                cmd = [audit, *cmd[1:]] if cmd[0] == "{audit}" else [sys.executable, *cmd]
                jobs[name] = keep, pool.submit(run, cmd)
        for name, (keep, job) in jobs.items():
            code, out = job.result()
            got = [x for x in out.splitlines() if x.startswith(keep) and x.strip()]
            new[name] = got
            if code:
                say(False, f"small cases, {name}", tail(out))
            elif not record:
                say(got == old.get(name), f"small cases, {name}", "" if got == old.get(name) else f"\n  recorded {old.get(name)}\n  now      {got}")
    if record and not failed:
        RECORD.write_text(json.dumps(old | new, indent=1) + "\n", encoding="utf-8", newline="\n")
        print("written", RECORD)


def papers():
    names = {x for f in (ROOT / "lean").glob("QecCert/*.lean")
             for x in re.findall(r"^(?:private |protected |noncomputable )*(?:theorem|def|structure|inductive|abbrev|lemma) ([\w.']+)", f.read_text(encoding="utf-8"), re.M)}
    names |= {x.split(".")[-1] for x in names}
    for paper in ("paper", "paper2"):
        here = ROOT / paper
        if not here.exists():
            continue
        with tempfile.TemporaryDirectory() as t:
            code, out = run([sys.executable, here / "tables.py", t])
            if not say(code == 0, f"{paper}: tables from the raw results", "" if code == 0 else tail(out)):
                continue
            made = {f.name: f.read_text(encoding="utf-8") for f in Path(t).glob("*.tex")}
        kept = {f.name: f.read_text(encoding="utf-8") for f in [*here.glob("tab_*.tex"), here / "numbers.tex"]}
        bad = sorted(k for k in made.keys() | kept.keys() if made.get(k) != kept.get(k))
        say(not bad, f"{paper}: {len(made)} files of tables and numbers agree with the raw results", ", ".join(bad))
        text = re.sub(r"(?<!\\)%.*", "", (here / "main.tex").read_text(encoding="utf-8"))
        macros = set(re.findall(r"\\newcommand\{\\(\w+)\}", kept["numbers.tex"]))
        unused = sorted(m for m in macros if not re.search(rf"\\{m}(?![A-Za-z])", text))
        used = set(re.findall(r"tab_\w+", text))
        there = {k[:-4] for k in kept if k.startswith("tab_")}
        say(used == there, f"{paper}: every table is used", ", ".join(sorted(used ^ there)))
        if unused:
            print(f"note    {paper}: numbers that the text does not use: {', '.join(unused)}")
        quoted = {x.replace(r"\_", "_") for x in re.findall(r"\\lean\{([^}]*)\}", text)}
        quoted = {x for x in quoted if re.fullmatch(r"[A-Za-z_][\w.']*", x) and "_" in x and not x.startswith("test_") and x not in NOT_OURS}
        lost = sorted(x for x in quoted if x.split(".")[-1] not in names)
        say(not lost, f"{paper}: {len(quoted)} quoted Lean names exist", ", ".join(lost))
        tests_ = {x.replace(r"\_", "_") for x in re.findall(r"\\lean\{(test\\_[^}]*)\}", text)}
        code_ = "".join(f.read_text(encoding="utf-8") for f in (ROOT / "tests").glob("*.py"))
        lost = sorted(x for x in tests_ if f"def {x}(" not in code_)
        say(not lost, f"{paper}: {len(tests_)} quoted tests exist", ", ".join(lost))


def main():
    quick, record = "--quick" in sys.argv, "--record" in sys.argv
    lean()
    cxx = compiler()
    tests()
    if quick:
        skip("small cases of the theory", "--quick")
    else:
        theory(cxx, record)
    papers()
    print()
    if skipped:
        print(f"{len(skipped)} parts were skipped:", *skipped, sep="\n  ")
    print("FAILED: " + "; ".join(failed) if failed else "Everything that was run agrees.")
    raise SystemExit(bool(failed))


if __name__ == "__main__":
    main()
