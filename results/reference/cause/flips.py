"""Logical flips without a decoder: which mechanisms flip the logical value, real shots against Q. See README.md in this folder.

    python flips.py EVENTS_FOLDER CALIBRATION_FOLDER

-log of the mean sign of a parity is the sum of theta = -log(1 - 2p) over the mechanisms that flip it. With L the logical flip and
D a detector, (T(L) + T(D) - T(L xor D)) / 2 is the sum over the mechanisms that flip both.
"""
import sys
from pathlib import Path

import numpy as np

from location import Run

T = lambda v: -np.log(np.maximum(1 - 2 * v.mean(0), 1e-3))
totals, joint = [], {}
print("experiment  T(L) real, Q, difference (s.e.) | sum over detectors of the shared part, real, Q | T summed over detectors, real, Q")
for f in sorted(Path(sys.argv[1]).glob("*.npz")):
    r, c = Run(f, sys.argv[2]), np.load(Path(sys.argv[2]) / f.name)
    row = []
    for k in ("real", "model"):
        y = (c[k + "_class"] != c[k + "_bad"]).astype(np.uint8)                # true logical flip
        x = r.x[k].astype(np.uint8)
        t = T(y)
        both = (t + T(x) - T(x ^ y[:, None, None])) / 2
        boot = np.array([T(y[i::20]) for i in range(20)]).std(ddof=1) / 20**0.5
        row += [t, boot, both.sum(), T(x).sum()]
        joint[f.stem, k] = both
    totals.append(row)
    print(f"{f.stem}  {row[0]:.3f} {row[4]:.3f} {row[0] - row[4]:+.3f} ({np.hypot(row[1], row[5]):.3f}) | {row[2]:.2f} {row[6]:.2f} | {row[3]:.2f} {row[7]:.2f}")
m = np.mean(totals, 0)
print(f"mean  {m[0]:.3f} {m[4]:.3f} {m[0] - m[4]:+.3f} | {m[2]:.2f} {m[6]:.2f} | {m[3]:.2f} {m[7]:.2f}")
a, b = (np.sum([joint[f.stem, k].sum(0) for f in sorted(Path(sys.argv[1]).glob("*.npz"))], 0) for k in ("real", "model"))
print("shared part by round, real:", a.round(2), "\n                        Q:", b.round(2))
