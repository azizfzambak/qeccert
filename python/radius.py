"""How far may the weights drift before a decision changes?

    python radius.py OUT.json SHOTS DETS.b8 OBS.b8 A.dem

Every weight of A may change by a factor between 1 - r and 1 + r, independently of the others. For every shot two numbers are proven,
both from robust verdicts on the grid LEVELS: the decision stays the same for all models up to `held`, and at `broken` there is a model
where it is wrong. The true radius lies in between. The grid ends are 0 (not even the first level is certified) and infinity.
"""
import json
import sys
from pathlib import Path

import numpy as np
import stim

import qectool as q
from robust import AROUND, STEP, around, class_weights, verdicts

LEVELS = [round(0.005 * 2 ** (k / 2), 5) for k in range(15)]


def bracket(model, dets, pred):
    held, broken, thin = np.zeros(len(dets)), np.full(len(dets), np.inf), 0
    for r in LEVELS:
        kind, margin, _ = verdicts(*around(model, r), dets, pred, slack=AROUND)
        thin += int(((kind == "undecided") & (margin < 0)).sum())
        held[kind == "correct"] = r
        new = (kind == "refutable") | (kind == "wrong")
        broken[new & np.isinf(broken)] = r
    if (held >= broken).any():
        raise SystemExit("a decision is both proven and refuted")
    return held, broken, thin


def main(out_file, shots, dets_file, obs_file, a):
    A = stim.DetectorErrorModel.from_file(a)
    read = lambda f, **k: stim.read_shot_data_file(path=f, format="b8", **k)[:int(shots)]
    dets, act = read(dets_file, num_detectors=A.num_detectors), read(obs_file, num_observables=1)[:, 0].astype(int)
    model = q.graphlike(A, STEP)
    W = class_weights(model, dets)
    pred, gap = W.argmin(1), abs(W[:, 0] - W[:, 1])
    bad = pred != act
    held, broken, thin = bracket(model, dets, pred)
    order = np.argsort(-gap, kind="stable")
    rows = []
    for r in LEVELS:
        keep = held >= r
        n = int(keep.sum())
        rows.append(dict(level=r, proven=n, refuted=int((broken <= r).sum()), errors=int(bad[keep].sum()), errors_same_number_by_gap=int(bad[order[:n]].sum())))
    step = np.searchsorted([0, *LEVELS, np.inf], broken) - np.searchsorted([0, *LEVELS], held)
    quant = lambda x: {str(p): None if np.isinf(v) else float(v) for p in (0.05, 0.25, 0.5, 0.75) for v in [np.quantile(x, p, method="lower")]}
    out = dict(shots=len(dets), detectors=model.m, mechanisms=len(model.mechs), step=STEP, held_quantiles=quant(held), broken_quantiles=quant(broken),
               refutable_only_after_rounding=thin, neighbouring_levels=int((step == 1).sum()), logical_errors=int(bad.sum()), levels=rows)
    Path(out_file).write_text(json.dumps(out, indent=1), encoding="utf-8", newline="\n")
    print(json.dumps(out), flush=True)


if __name__ == "__main__":
    main(*sys.argv[1:])
