"""Added after the numbers of split.py were seen (exploratory).

    python after.py RUNS_FOLDER MEMORY_RUNS_FOLDER
"""
import sys
from pathlib import Path

import numpy as np

files = sorted(Path(sys.argv[1]).glob("q*.npz"))
total = np.zeros(4)
low = np.zeros((2, 3))
slow = []
for f in files:
    r, m = np.load(f), np.load(Path(sys.argv[2]) / f.name)
    p = {n: np.nan_to_num(r[n + "_risk"] * r[n + "_weight"]) for n in ("real", "model")}
    # model event counts of memory_check: the same shots except where another fit shifted the sampler, so only where they are the same
    same = np.array_equal(r["model_bad"], m["model_bad"])
    if same:
        a, b = m["real_events"], m["model_events"]
        na, nb = np.bincount(a, minlength=121), np.bincount(b, minlength=121)
        w = (na / np.maximum(nb, 1))[b]
        total += p["real"].sum(), p["model"].sum(), (w * p["model"]).sum(), 1
    for k, n in enumerate(("real", "model")):
        c = np.nan_to_num(r[n + "_risk"], nan=1) < 0.05
        low[k] += p[n][c].sum(), (r[n + "_weight"] * r[n + "_bad"])[c].sum(), r[n + "_bad"].sum()
    # slow change: predicted and counted failures in ten consecutive parts
    slow.append([[v.reshape(10, -1).sum(1) for v in (p["real"], r["real_bad"].astype(float))]])
print(f"experiments with identical model shots: {total[3]:.0f}; predicted failures real {total[0]:.0f}, model {total[1]:.0f}, model weighted to the real event counts {total[2]:.0f}")
for n, v in zip(("real", "model"), low):
    print(f"{n}: shots with risk below 0.05: predicted {v[0]:.0f}, counted {v[1]:.0f}; all failures {v[2]:.0f}")
s = np.sum(slow, axis=(0, 1))
print("ten consecutive parts, all experiments: predicted", s[0].round().astype(int), "counted", s[1].astype(int))
