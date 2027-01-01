"""python odd_shots.py RUNS   failures of the approximate class sums (the decoder of this folder) on the odd-numbered d=5 shots, ten cycles

RUNS: a folder of decoder-switch-trial. google = published rates, refit_runs = rates fitted to the events of the other half of the shots.
Decision: heavier class of the recursion with 1,000 states on the 15 % of shots with the weakest matching signal, correlated matching elsewhere."""
import sys
from pathlib import Path
import numpy as np
for folder in ("google", "refit_runs"):
    n = bad = libra = 0
    for f in sorted((Path(sys.argv[1]) / folder).glob("d5_at_*_r10.npz")):
        r = np.load(f); sent = ~np.isnan(r["z"][:, 0]); d = np.where(sent, r["z"][:, 1] > r["z"][:, 0], r["co"])[1::2]; a = r["actual"][1::2]
        n += len(a); bad += int((d != a).sum()); libra += int((r["pub_libra"][1::2] != a).sum())
    print(f"{folder}: shots {n} failures {bad} (Libra on the same shots {libra})")
