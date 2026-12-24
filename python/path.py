"""How many decisions are proven for every model on the segment between two error models of the same circuit?

    python path.py OUT.json SHOTS DETS.b8 OBS.b8 A.dem B.dem

The models are a * A + b * B with a, b >= 0, so all weights move together from one model to the other, and a common factor plays no
role. The prediction tested is the class of the lightest fault in A. A shot is `constant`, or `refutable` with an explicit model
p * A + q * B in which the prediction is wrong.
"""
import json
import subprocess
import sys
import tempfile
import time
from collections import Counter
from pathlib import Path

import numpy as np
import stim

import pm_duals
import qectool as q

STEP = "0.000001"
E = 2               # stored weights are doubled floors: at most two units below the true ones
CHUNK = 1000


def verdicts(A, B, dets, pred, e=E):
    """Verdict lines, number of faults used by each `constant` proof, bytes of the certificates, and seconds (generation, check)."""
    res, parts, size, sec = [], [], 0, np.zeros(2)
    for a in range(0, len(dets), CHUNK):
        with tempfile.TemporaryDirectory() as t:
            out = Path(t)
            q.write_inputs(out, A, [np.flatnonzero(r).tolist() for r in dets[a:a + CHUNK]], [[0] * int(x) for x in pred[a:a + CHUNK]], None)
            (out / "other.dem").write_text(B.text(), encoding="utf-8", newline="\n")
            t0 = time.time()
            subprocess.run([pm_duals.TOOL, "path", out / "model.dem", out / "shots.txt", out / "other.dem", out / "body.txt", str(e)], check=True)
            t1 = time.time()
            body = (out / "body.txt").read_text(encoding="utf-8")
            head = f"qeccert 1\ndem {q.sha(out / 'model.dem')}\nshots {q.sha(out / 'shots.txt')}\npath {e} {q.sha(out / 'other.dem')}\n"
            (out / "cert.txt").write_text(head + body + "end\n", encoding="utf-8", newline="\n")
            t2 = time.time()
            r = subprocess.run([q.CHECK, out / "model.dem", out / "shots.txt", out / "cert.txt", out / "other.dem", f"--path={e}"],
                               capture_output=True, text=True)
            sec += t1 - t0, time.time() - t2
        if r.returncode:
            raise SystemExit(f"checker exit {r.returncode}: {r.stderr or r.stdout[-300:]}")
        res += q.verdicts(r.stdout)
        parts += [s.count("\nw ") for s in body.split("shot ")[1:]]
        size += len(body)
    return res, np.array(parts), size, tuple(sec)


def main(out_file, shots, dets_file, obs_file, a, b):
    A, B = (stim.DetectorErrorModel.from_file(f) for f in (a, b))
    read = lambda f, **k: stim.read_shot_data_file(path=f, format="b8", **k)[:int(shots)]
    dets, act = read(dets_file, num_detectors=A.num_detectors), read(obs_file, num_observables=1)[:, 0].astype(int)
    model, other = q.graphlike(A, STEP), q.graphlike(B, STEP)
    if [(e.dets, e.obs) for e in model.mechs] != [(e.dets, e.obs) for e in other.mechs]:
        raise SystemExit("the two models differ in their mechanisms")
    W, V = (pm_duals.both(m, dets)[0] * float(STEP) / 2 for m in (model, other))
    pred, gap = W.argmin(1), abs(W[:, 0] - W[:, 1])
    flip, bad = pred != V.argmin(1), pred != act
    res, parts, size, seconds = verdicts(model, other, dets, pred)
    kind = np.array([v[0] for v in res])
    good = kind == "constant"
    if (good & flip).any():
        raise SystemExit("a decision proven for the whole segment differs between its two ends")
    keep = np.argsort(-gap, kind="stable")[:good.sum()]
    inside = [v for v, f in zip(res, flip) if v[0] == "refutable" and not f]
    out = dict(shots=len(dets), detectors=model.m, mechanisms=len(model.mechs), step=STEP,
               **{k: int((kind == k).sum()) for k in ("constant", "refutable", "undecided")},
               decision_differs_at_the_ends=int(flip.sum()), refutable_only_inside=len(inside),
               faults_per_proof={str(k): n for k, n in sorted(Counter(parts[good].tolist()).items())},
               logical_errors=int(bad.sum()), logical_errors_constant=int(bad[good].sum()), logical_errors_same_number_by_gap=int(bad[keep].sum()),
               largest_gap_not_constant=round(float(gap[~good].max()), 4) if (~good).any() else None,
               bytes_per_shot=round(size / len(dets)), seconds_generate_check=[round(s, 1) for s in seconds])
    Path(out_file).write_text(json.dumps(out, indent=1), encoding="utf-8", newline="\n")
    print(json.dumps(out), flush=True)


if __name__ == "__main__":
    main(*sys.argv[1:])
