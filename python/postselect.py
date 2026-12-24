"""Post-selection on the certified gap for hardware data, with exact confidence intervals.

    python postselect.py OUT.json SHOTS DETS.b8 OBS.b8 MODEL.dem

A shot is accepted at threshold t if the checker proves that every fault outside the predicted class is heavier than the reported
one by at least t for the unrounded weights. The thresholds are fixed in advance. The intervals are Clopper-Pearson at level
1 - 0.05/(number of thresholds), so all of them hold together with probability at least 95 %, if shots are independent.
Certificates come from PyMatching's own duals (pm_duals.py).
"""
import json
import sys
import tempfile
from pathlib import Path

import numpy as np
import stim
from scipy.stats import beta

import pm_duals
import qectool as q

STEP = "0.000001"
THRESHOLDS = (0, 1, 2, 3, 4, 6)


def interval(k, n, level):
    """Clopper-Pearson interval for k events in n trials."""
    a = (1 - level) / 2
    return (float(beta.ppf(a, k, n - k + 1)) if k else 0.0, float(beta.ppf(1 - a, k + 1, n - k)) if k < n else 1.0)


def margins(model, dets, chunk=5000):
    """Class of PyMatching's lightest fault, certified margin for the unrounded weights (not positive: open), number of exact bounds."""
    pred, res, exact = [], [], 0
    for i in range(0, len(dets), chunk):
        d = dets[i:i + chunk]
        best, W, faults = pm_duals.classes(model, d)
        with tempfile.TemporaryDirectory() as t:
            out = Path(t)
            q.write_inputs(out, model, [np.flatnonzero(r).tolist() for r in d], [[0] * int(p) for p in best], faults)
            pm_duals.certify(out, 1 - best)
            code, text, err = q.check(out)
            if code:
                raise SystemExit(f"checker exit {code}: {err or text[-300:]}")
        v = q.verdicts(text)
        exact += sum(int(x[1]) == int(W[j, 1 - best[j]]) for j, x in enumerate(v))
        pred.append(best); res.append(q.real_margin(v, STEP))
    return np.concatenate(pred), np.concatenate(res), exact


def table(gap, bad):
    """Accepted shots and logical errors for every threshold."""
    level, rows = 1 - 0.05 / len(THRESHOLDS), []
    for t in THRESHOLDS:
        ok = gap > 0 if t == 0 else gap >= t
        n, k = int(ok.sum()), int(bad[ok].sum())
        lo, hi = interval(k, n, level) if n else (0.0, 1.0)
        rows.append(dict(threshold=t, accepted=n, errors=k, low=round(lo, 7), high=round(hi, 7)))
    return rows


def main(out_file, shots, dets_file, obs_file, dem_file):
    dem = stim.DetectorErrorModel.from_file(dem_file)
    read = lambda f, **k: stim.read_shot_data_file(path=f, format="b8", **k)[:int(shots)]
    dets, act = read(dets_file, num_detectors=dem.num_detectors), read(obs_file, num_observables=1)[:, 0].astype(int)
    model = q.graphlike(dem, STEP)
    pred, gap, exact = margins(model, dets)
    bad = pred != act
    res = dict(shots=len(dets), detectors=model.m, step=STEP, bound_exact=exact, logical_errors=int(bad.sum()), rows=table(gap, bad))
    Path(out_file).write_text(json.dumps(res, indent=1), encoding="utf-8", newline="\n")
    print(json.dumps(res), flush=True)


if __name__ == "__main__":
    main(*sys.argv[1:])
