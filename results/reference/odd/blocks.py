"""python blocks.py   the test of test.py without independence of neighbouring shots (added after a review, after all results were known)

Consecutive odd shots are joined into blocks. The expected excess of a block, failures minus proven upper limits, is at most 0 if every
single shot follows the model, also if shots within a block depend on each other (linearity). If different blocks are independent, a one-sided t-test over the blocks
bounds the chance of the observed mean excess, up to the normal approximation of block sums. Blocks of one experiment stay together in the sign count."""
import csv, gzip
from pathlib import Path
import numpy as np
from scipy.stats import t as student
X = [np.array(list(csv.reader(gzip.open(f, "rt")))[1:], float) for f in sorted(Path(__file__).resolve().parent.glob("d5*.csv.gz"))]
excess = [(a[:, 1] != a[:, 2]) - a[:, 5] for a in X]
for B in (250, 500, 1250, 2500, 5000, 12500, 25000):
    v = np.concatenate([e.reshape(-1, B).sum(1) for e in excess]); n = len(v)
    z = v.mean() / (v.std(ddof=1) / np.sqrt(n))
    print(f"block {2 * B} blocks {n} mean excess {v.mean():.2f} sd {v.std(ddof=1):.2f} t {z:.2f} p {student.sf(z, n - 1):.1e} positive {(v > 0).sum()}")
