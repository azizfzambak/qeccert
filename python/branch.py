"""Branch certificates: which shots do they settle that a single witness does not, and at what size?

    python branch.py OUT.json SHOTS DETS.b8 A.dem B.dem NODES [LOOK]

The box is the one of robust.py: between two models of the same experiment, B rescaled by one factor. The prediction tested is the class
of the lightest fault in A. All verdicts come from the Lean checker. NODES bounds the search tree of one shot,
LOOK is the number of candidates that are tried one step ahead before a branch.
The environment variable JOBS sets how many processes work side by side (default 1).
"""
import json
import os
import sys
import tempfile
import time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import numpy as np
import stim

import pm_duals
import qectool as q
import robust

CHUNK = 2000
SLACK = 2           # units by which an end of a stored interval may lie outside the unrounded one


def judge(lo, hi, dets, pred, nodes, look=8):
    """Verdicts with their margins, check times in ms, certificates (lines of each shot), seconds for generation and check, summed over all
    processes, and generation times in ms."""
    def part(a, b):
        with tempfile.TemporaryDirectory() as t:
            out = Path(t)
            q.write_inputs(out, lo, [np.flatnonzero(r).tolist() for r in dets[a:b]], [[0] * int(x) for x in pred[a:b]], None, hi)
            t0 = time.time()
            pm_duals.certify_robust(out, nodes, look)
            t1 = time.time()
            code, text, err = q.check(out, "--time")
            sec = t1 - t0, time.time() - t1
            if code:
                raise SystemExit(f"checker exit {code}: {err or text[-300:]}")
            v = q.verdicts(text)
            certs = [c.splitlines()[1:] for c in (out / "cert.txt").read_text(encoding="utf-8").removesuffix("end\n").split("\nshot ")[1:]]
            made = [int(x) / 1e6 for x in (out / "body.txt.ns").read_text(encoding="utf-8").split()]
            return [x[:-1] for x in v], [int(x[-1]) / 1e6 for x in v], certs, made, sec

    jobs = int(os.environ.get("JOBS", "1"))
    step = min(CHUNK, max(1, len(dets) // (10 * jobs))) if jobs > 1 else CHUNK
    with ThreadPoolExecutor(jobs) as pool:
        parts = list(pool.map(lambda a: part(a, a + step), range(0, len(dets), step)))
    verdict, ms, certs, made = ([x for p in parts for x in p[i]] for i in range(4))
    return verdict, ms, certs, np.sum([p[4] for p in parts], axis=0), made


def refuted_unrounded(hi, cert, gap, slack):
    """Does the refutation also name a model inside the box before rounding, if each end of the stored box is off by at most `slack` units?

    Take the ends of the true intervals at the corner of the fault F. There F weighs at most `slack` more per mechanism than stored. A stored
    weight h > 0 becomes at least h - slack >= h (1 - slack / low), where `low` is the smallest positive one, and with it every fault of the class.
    """
    F = [int(x) for x in cert[0].split()[2:]]
    bound = q.packing_value(cert[1][2:])        # accepted by the checker: every fault of the class weighs at least this much at the corner
    low = min(e.weight for e in hi.mechs if e.weight > 0)
    weight = bound - gap
    return low >= slack and bound * (low - slack) >= (weight + slack * len(F)) * low


def spread(x):
    return dict(median=float(np.median(x)), p90=float(np.quantile(x, 0.9)), max=float(max(x))) if len(x) else None


def main(out_file, shots, dets_file, a, b, nodes, look=8):
    A, B = (stim.DetectorErrorModel.from_file(f) for f in (a, b))
    dets = stim.read_shot_data_file(path=dets_file, format="b8", num_detectors=A.num_detectors)[:int(shots)].astype(np.uint8)
    lo, hi, _ = q.box([A, B], robust.STEP)
    pred = robust.class_weights(q.graphlike(A, robust.STEP), dets).argmin(1)
    one, _, _, sec1, _ = judge(lo, hi, dets, pred, 0)
    verdict, ms, certs, sec, made = judge(lo, hi, dets, pred, int(nodes), int(look))
    one, tree = [x[0] for x in one], [x[0] for x in verdict]
    if any(x != y for x, y in zip(one, tree) if x != "undecided"):
        raise SystemExit("a verdict changed")
    new = [i for i, c in enumerate(certs) if c and c[0].startswith("branch ")]
    leaves = [[x for x in certs[i] if x.startswith("w ")] for i in new]
    fails = [i for i, x in enumerate(tree) if x == "refutable"]
    assert all(len(certs[i]) == 2 and certs[i][0].startswith("c ") and certs[i][1].startswith("a ") for i in fails)
    res = dict(shots=len(dets), nodes=int(nodes), look=int(look), detectors=lo.m, mechanisms=len(lo.mechs), single=dict(Counter(one)), branch=dict(Counter(tree)),
               settled=dict(Counter(y for x, y in zip(one, tree) if x == "undecided")), leaves=spread([len(x) for x in leaves]),
               witnesses=spread([len(set(x)) for x in leaves]), two_witnesses=sum(len(set(x)) == 2 for x in leaves),
               kilobytes=spread([sum(len(x) + 1 for x in certs[i]) / 1000 for i in new]), check_ms=spread([ms[i] for i in new]),
               generate_ms=spread([made[i] for i in new]), generate_ms_open=spread([made[i] for i, x in enumerate(tree) if x == "undecided"]),
               refuted_unrounded=sum(refuted_unrounded(hi, certs[i], int(verdict[i][1]), SLACK) for i in fails),
               refuted_unrounded_lean=sum(int(verdict[i][1]) > SLACK * len(lo.mechs) for i in fails),
               seconds_single=[round(x, 1) for x in sec1], seconds_branch=[round(x, 1) for x in sec])
    Path(out_file).write_text(json.dumps(res, indent=1) + "\n", encoding="utf-8", newline="\n")
    print(out_file, json.dumps(res), flush=True)


if __name__ == "__main__":
    main(*sys.argv[1:])
