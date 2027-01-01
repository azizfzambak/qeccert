"""Split of the gap between real and model failures. See README.md in this folder.

    python split.py RUNS_FOLDER
"""
import sys
from pathlib import Path

import numpy as np

BLOCK, DRAWS = 500, 4000
rng = np.random.default_rng(3)
files = sorted(Path(sys.argv[1]).glob("q*.npz"))
runs = [dict(np.load(f)) for f in files]


def blocks(r):
    """Per block of consecutive shots: failures and predicted failures, real and model."""
    cols = []
    for n in ("real", "model"):
        cols += [r[n + "_bad"].astype(float), np.nan_to_num(r[n + "_risk"] * r[n + "_weight"])]
    return np.array(cols).reshape(4, -1, BLOCK).sum(2)


def split(t):
    """C, B, R, gap and the share of C from the four totals."""
    f, p, g, q = t
    return np.array([f - p, p - q, g - q, f - g, (f - p) / (f - q)])


total, draws = np.zeros(4), np.zeros((DRAWS, 4))
print("experiment   failures real / model   predicted real / model   C, B, R   share of C")
for f, r in zip(files, runs):
    b = blocks(r)
    t = b.sum(1)
    total += t
    m = b.shape[1]
    draws += np.c_[tuple(b[i:i + 2][:, rng.integers(m, size=(DRAWS, m))].sum(2).T for i in (0, 2))]
    c = split(t)
    print(f"{f.stem}   {t[0]:.0f} / {t[2]:.0f}   {t[1]:.0f} / {t[3]:.0f}   {c[0]:.0f}, {c[1]:.0f}, {c[2]:.0f}   {c[4]:.2f}")
low, high = np.percentile(np.array([split(d) for d in draws]), [2.5, 97.5], axis=0)
print(f"\nall: failures {total[0]:.0f} / {total[2]:.0f}, predicted {total[1]:.0f} / {total[3]:.0f}")
for name, v, l, h in zip(("C miscalibration", "B harder syndromes", "R check", "gap", "share of C in C + B"), split(total), low, high):
    d = 2 if name.startswith("share") else 0
    print(f"  {name}: {v:.{d}f} [{l:.{d}f}, {h:.{d}f}]")

get = lambda n, k: np.concatenate([r[f"{n}_{k}"] for r in runs])
edges = np.array([0, 1e-4, 1e-3, 0.01, 0.05, 0.1, 0.2, 0.3, 0.4, 0.45, 0.5, 1.001])
print("\nrisk class        real: shots, predicted, counted, ratio        model: shots, predicted, counted, ratio")
rows = {}
for n in ("real", "model"):
    risk, w, bad = get(n, "risk"), get(n, "weight"), get(n, "bad")
    k = ~np.isnan(risk)
    g = np.digitize(risk[k], edges) - 1
    rows[n] = [np.bincount(g, v, len(edges) - 1) for v in (w[k], (w * risk)[k], (w * bad)[k])]
for i in range(len(edges) - 1):
    print(f"{edges[i]:.4f}-{min(edges[i + 1], 1):.4f}  " + "      ".join(f"{s:9.0f} {p:7.0f} {b:7.0f} {b / max(p, 1e-9):6.2f}" for s, p, b in (tuple(v[i] for v in rows[n]) for n in ("real", "model"))))
print("weakest 15 %: counted / predicted, real and model:", *(f"{get(n, 'bad')[s].sum()} / {get(n, 'risk')[s].sum():.0f}" for n in ("real", "model") for s in [get(n, "sent")]))
