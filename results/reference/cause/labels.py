"""Logical label of pairs of detection events, real shots against Q (diagnostic, uses logical outcomes). See README.md in this folder.

    python labels.py EVENTS_FOLDER CALIBRATION_FOLDER

theta(S) = sum of -log(1 - 2p) over the mechanisms that contain S, by inclusion and exclusion over the parities of S (bulk rounds).
With the logical flip L as a further detector: theta(D, D') all mechanisms with both, theta(D, D', L) those that also flip L.
"""
import sys
from collections import defaultdict
from pathlib import Path

import numpy as np

from location import Run

B = 10
T = lambda ones, n: -np.log(np.maximum(1 - 2 * ones / n, 0.02))
kinds, top = defaultdict(list), []
for f in sorted(Path(sys.argv[1]).glob("*.npz")):
    r, c, o = Run(f, sys.argv[2]), np.load(Path(sys.argv[2]) / f.name), {}
    keep = np.flatnonzero((r.x["model"].sum(0) > 0).sum(1) > 3)
    P = [r.places[i] for i in keep]
    for k in ("real", "model"):
        y = (c[k + "_class"] != c[k + "_bad"]).astype(np.float32)
        x = r.x[k][:, keep, 2:10]
        n, p, t = x.shape
        size = n // B
        parts = []
        for b in range(B):
            u, v = x[b * size:(b + 1) * size].reshape(size, -1), 1 - 2 * y[b * size:(b + 1) * size]
            s = 1 - 2 * u
            with_l = s * v[:, None]
            m = lambda a: (size - a) / 2
            one, l, onel = T(m(s.sum(0)), size), T(m(v.sum()), size), T(m(with_l.sum(0)), size)
            two, twol = T(m(s.T @ s), size), T(m(with_l.T @ s), size)
            pair = (one[:, None] + one - two) / 2
            triple = (l + one[:, None] + one - onel[:, None] - onel - two + twol) / 4
            parts.append([pair, triple])
        o[k] = np.array(parts).reshape(B, 2, p, t, p, t)
    for lag in (0, 1):
        z = {k: np.mean([v[:, :, :, i, :, i + lag] for i in range(8 - lag)], 0) for k, v in o.items()}     # block, pair or triple, place, place
        m, e = {k: v.mean(0) for k, v in z.items()}, np.hypot(*(v.std(0, ddof=1) / B**0.5 for v in z.values()))
        for i, a in enumerate(P):
            for j, b in enumerate(P):
                d = sorted((abs(a[0] - b[0]), abs(a[1] - b[1])))
                if (lag == 0 and i >= j) or d[1] > 2:
                    continue
                name = {(0, 0): "same place", (1, 1): "touching", (0, 2): "two apart, straight", (2, 2): "two apart, diagonal"}[tuple(map(int, d))]
                w = (m["real"][0, i, j], m["model"][0, i, j], m["real"][1, i, j], m["model"][1, i, j], e[0, i, j], e[1, i, j])
                kinds[name, lag].append(w)
                top.append((abs(w[2] - w[3]) / w[5], f.stem, tuple(map(int, a)), tuple(map(int, b)), lag, *w))
print("kind, lag, pairs | theta of the pair, mean x 1e-4: real, Q | with a logical flip: real, Q, difference (s.e.)")
for k in sorted(kinds):
    v = 1e4 * np.array(kinds[k])
    print(f"{k[0]}, {k[1]}, {len(v)} | {v[:, 0].mean():7.1f} {v[:, 1].mean():7.1f} | {v[:, 2].mean():7.1f} {v[:, 3].mean():7.1f} {(v[:, 2] - v[:, 3]).mean():+6.1f} ({np.sqrt((v[:, 5] ** 2).sum()) / len(v):.1f})")
print("largest differences of the part with a logical flip (x 1e-4)")
for z, n, a, b, lag, *w in sorted(top, reverse=True)[:25]:
    print(f"  {n} {a}-{b} lag {lag}: pair {1e4 * w[0]:.0f} / {1e4 * w[1]:.0f}, with L {1e4 * w[2]:.0f} / {1e4 * w[3]:.0f}, {z:.1f} s.e.")
