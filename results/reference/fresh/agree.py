"""python agree.py   Do the two samples have the same failure rate? Counts of Table 4: first sample (1,000 shots per experiment), second sample (2,000)."""
import math
import numpy as np
F = [(29, 46), (28, 42), (29, 48), (25, 47), (38, 76), (35, 55), (37, 61), (29, 55)]
a, b = map(sum, zip(*F)); q = (a + b) / 24000
print("rates", a / 8000, b / 16000, "z", (a / 8000 - b / 16000) / math.sqrt(q * (1 - q) * (1 / 8000 + 1 / 16000)))
rng = np.random.default_rng(1); draws = [rng.hypergeometric(x + y, 3000 - x - y, 1000, 200000) for x, y in F]
def chi(x, t): q = t / 3000; e = 1000 * q; return (x - e) ** 2 / (e * (1 - q)) + (t - x - 2 * e) ** 2 / (2 * e * (1 - q))
seen, null = sum(chi(x, x + y) for x, y in F), sum(chi(d, x + y) for d, (x, y) in zip(draws, F))
print("pattern over the experiments: chi^2", round(seen, 2), "p", (null >= seen - 1e-9).mean())
mean = (a + b) / 3
print("total, shots permuted within each experiment: p", (abs(sum(draws) - mean) >= abs(a - mean) - 1e-9).mean())
