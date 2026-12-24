"""How many decisions are proven for every model between two error models of the same circuit?

    python robust.py OUT.json SHOTS DETS.b8 OBS.b8 A.dem B.dem [EPS,EPS,...]

A.dem and B.dem are two models of the experiment, for example with two priors or from two calibrations. B is rescaled by one factor
(see `qectool.box`). The prediction tested is the class of the lightest fault in A. Reported: robust verdicts for the box spanned
by A and B; the same without the common factor; the simple bound that takes all weights of the other class low and all weights of
the reported class high; and boxes A*(1-eps) .. A*(1+eps).
"""
import json
import sys
import tempfile
import time
from pathlib import Path

import numpy as np
import pymatching
import stim

import pm_duals
import qectool as q

STEP = "0.000001"


CHUNK = 5000
AROUND = 6          # units, see `around`
SIDE = 1000         # shots for the box without the common factor and for the relative boxes


def verdicts(lo, hi, dets, pred, maker=None, slack=2):
    """Robust verdicts, margins and seconds (generation, check). `maker` writes the certificates: by default certifier/pm_duals if it
    has been built, else certifier/certify.

    The stored box may stick out of the intervals it was rounded from by up to `slack` units at each end. That is harmless for
    `correct` and `wrong`. A `refutable` counts only with a margin above slack * (number of mechanisms), so that some model within
    the intervals themselves refutes the prediction (Lean: robust_refutable_within). Otherwise it becomes `undecided`, with the
    margin negated."""
    maker = maker or (pm_duals.certify_robust if pm_duals.TOOL.exists() else q.certify)
    kind, gap, sec = [], [], np.zeros(2)
    for a in range(0, len(dets), CHUNK):
        d, p = dets[a:a + CHUNK], pred[a:a + CHUNK]
        with tempfile.TemporaryDirectory() as t:
            out = Path(t)
            q.write_inputs(out, lo, [np.flatnonzero(r).tolist() for r in d], [[0] * int(x) for x in p], None, hi)
            t0 = time.time()
            maker(out)
            t1 = time.time()
            code, text, err = q.check(out)
            sec += t1 - t0, time.time() - t1
        if code:
            raise SystemExit(f"checker exit {code}: {err or text[-300:]}")
        v = q.verdicts(text)
        kind += [x[0] for x in v]
        gap += [int(x[1]) if len(x) > 1 else 0 for x in v]
    kind, gap = np.array(kind, dtype=object), np.array(gap)
    thin = (kind == "refutable") & (gap <= slack * len(lo.mechs))
    kind[thin], gap[thin] = "undecided", -gap[thin]
    return kind, gap * float(STEP) / 2, tuple(sec)


def class_weights(model, dets):
    """Weight of a lightest fault of class 0 and of class 1, from PyMatching; used only for comparisons, never for a verdict."""
    return pm_duals.both(model, dets)[0] * float(STEP) / 2


def around(model, eps):
    """Integer box around A*(1-eps) .. A*(1+eps); the stored weights are doubled floors of A's weights. Each end is less than
    2 + eps rounding steps, so at most AROUND units for eps <= 1, outside the interval of the unrounded weight."""
    w = np.array([e.weight for e in model.mechs]) // 2
    build = lambda x: q.Model(model.m, model.k, tuple(q.Mechanism(e.dets, e.obs, 2 * int(y)) for e, y in zip(model.mechs, x)))
    return build(np.floor(w * (1 - eps))), build(np.ceil((w + 1) * (1 + eps)))


def main(out_file, shots, dets_file, obs_file, a, b, eps="0.01,0.02,0.05,0.1,0.2"):
    A, B = (stim.DetectorErrorModel.from_file(f) for f in (a, b))
    read = lambda f, **k: stim.read_shot_data_file(path=f, format="b8", **k)[:int(shots)]
    dets, act = read(dets_file, num_detectors=A.num_detectors), read(obs_file, num_observables=1)[:, 0].astype(int)
    model, other = q.graphlike(A, STEP), q.graphlike(B, STEP)
    W, V = class_weights(model, dets), class_weights(other, dets)
    pred, gap, flip = W.argmin(1), abs(W[:, 0] - W[:, 1]), W.argmin(1) != V.argmin(1)
    bad = pred != act
    row = np.arange(len(dets))
    lo, hi, scale = q.box([A, B], STEP)
    la, lb = (np.array([e.weight for e in m.mechs]) * float(STEP) / 2 for m in (lo, hi))
    kind, margin, seconds = verdicts(lo, hi, dets, pred)
    good = kind == "correct"
    counts = lambda k: {x: int((k == x).sum()) for x in ("correct", "wrong", "refutable", "undecided")}
    thin = int(((kind == "undecided") & (margin < 0)).sum())
    if (good & flip).any():
        raise SystemExit("a decision proven for the whole box differs between its two models")
    keep = np.argsort(-gap, kind="stable")[:good.sum()]
    Wlo, Whi = class_weights(lo, dets), class_weights(hi, dets)
    simple = Wlo[row, 1 - pred] > Whi[row, pred]
    if (simple & ~good).any():
        print("note: simple bound succeeds on", int((simple & ~good).sum()), "shots where the generator found no robust certificate")
    lo1, hi1, _ = q.box([A, B], STEP, rescale=False)
    n = min(SIDE, len(dets))
    side = lambda lo, hi, slack=2: dict(shots=n, **counts(verdicts(lo, hi, dets[:n], pred[:n], slack=slack)[0]))
    res = dict(shots=len(dets), detectors=model.m, mechanisms=len(model.mechs), step=STEP, factor=scale[1],
               interval_width_quantiles={str(p): round(float(np.quantile(lb - la, p)), 4) for p in (0.05, 0.5, 0.95, 1)},
               median_weight=round(float(np.median(la)), 4), box=counts(kind), refutable_only_after_rounding=thin, box_without_factor=side(lo1, hi1),
               simple_bound=int(simple.sum()), decision_differs=int(flip.sum()), differs_and_not_robust=int((flip & ~good).sum()),
               logical_errors=int(bad.sum()), logical_errors_robust=int(bad[good].sum()), logical_errors_same_number_by_gap=int(bad[keep].sum()),
               largest_gap_not_robust=round(float(gap[~good].max()), 4) if (~good).any() else None,
               smallest_gap_robust=round(float(gap[good].min()), 4) if good.any() else None,
               seconds_generate_check=[round(s, 1) for s in seconds],
               relative={e: side(*around(model, float(e)), AROUND) for e in eps.split(",") if e})
    Path(out_file).write_text(json.dumps(res, indent=1), encoding="utf-8", newline="\n")
    print(json.dumps(res), flush=True)


if __name__ == "__main__":
    main(*sys.argv[1:])
