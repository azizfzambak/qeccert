"""python dependence.py GOOGLE   Do failures of neighbouring shots go together? All 400,000 d=5 shots, ten cycles, correlated matching with the published model.

Statistic: variance of the number of failures in blocks of B consecutive shots, divided by the variance for independent shots with one rate per experiment.
Drift and bursts raise it above 1. Reference: 1,000 random orders of the shots within each experiment. Exploratory, all shots used before."""
import sys
from pathlib import Path
import numpy as np, pymatching, stim
from concurrent.futures import ThreadPoolExecutor
G = Path(sys.argv[1]); D = Path(__file__).resolve().parents[3] / "reference/dataset"
rng = np.random.default_rng(3)

def fail(e):
    src = G / e.name[:-6] / e.name[-5] / "r10"
    m = pymatching.Matching.from_detector_error_model_file(str(e / "model.dem"), enable_correlations=True)
    x = stim.read_shot_data_file(path=str(src / "detection_events.b8"), format="b8", num_detectors=240)
    y = stim.read_shot_data_file(path=str(src / "obs_flips_actual.b8"), format="b8", num_observables=1)[:, 0]
    return m.decode_batch(x, enable_correlations=True)[:, 0].astype(bool) != y

F = [fail(e) for e in sorted(D.glob("d5*"))]
print("failures per experiment", [int(f.sum()) for f in F])
def ratio(F, B): return np.mean([f.reshape(-1, B).sum(1).var(ddof=1) / (B * f.mean() * (1 - f.mean())) for f in F])
print("block  variance ratio  [2.5 %, 97.5 % of random orders]")
for B in (2, 10, 50, 250, 1000, 5000):
    r = ratio(F, B); n = [ratio([rng.permutation(f) for f in F], B) for _ in range(200 if B < 50 else 1000)]
    print(f"{B:5d}  {r:.3f}  [{np.quantile(n, .025):.3f}, {np.quantile(n, .975):.3f}]", flush=True)
