"""python test.py   the test of PLAN.md and its secondary results, from the files next to it"""
import csv, gzip, math
from fractions import Fraction
from pathlib import Path
import numpy as np
from concurrent.futures import ProcessPoolExecutor
HERE = Path(__file__).resolve().parent; DATA = HERE.parents[2] / "reference/dataset"
def tail(job, ONE=256):                                   # as in paper3/tables.py: upper limit on P(at least k failures)
    q, k = job; law = np.zeros(int(k), object); law[0] = 1 << ONE
    for x in q:
        u = int(math.ceil(Fraction(float(x)) * (1 << ONE))); up = law * u
        law = law * ((1 << ONE) - u); law[1:] += up[:-1]; law >>= ONE
    p = Fraction((1 << ONE) - int(law.sum()), 1 << ONE); return math.nextafter(float(p), 1)
def ratio(E, B): return np.mean([((f - q).reshape(-1, B).sum(1) ** 2).mean() / (q * (1 - q)).mean() / B for f, q in E])
if __name__ == "__main__":
    X = {}
    for f in sorted(HERE.glob("d5*.csv.gz")):
        a = np.array(list(csv.reader(gzip.open(f, "rt")))[1:], float); X[f.name[:-7]] = a
    A = np.concatenate(list(X.values())); fail, u, l, q = A[:, 1] != A[:, 2], A[:, 5], A[:, 4], A[:, 6]
    old = np.concatenate([np.isin(a[:, 0], np.loadtxt(DATA / n / "google_shot_numbers.txt")) for n, a in X.items()])
    jobs = [(u, fail.sum()), (u[~old], fail[~old].sum())] + [(a[:, 5], (a[:, 1] != a[:, 2]).sum()) for a in X.values()]
    with ProcessPoolExecutor(4) as pool: p = list(pool.map(tail, jobs))
    print(f"all {len(A)} shots {len(X)} open {int((A[:, 3] == 0).sum())} failures {fail.sum()} lower {l.sum():.2f} kept {q.sum():.2f} upper {math.ceil(u.sum() * 100) / 100:.2f} p {p[0]:.3e} sd {math.sqrt((u * (1 - u)).sum()):.2f}")
    print(f"without-dataset {(~old).sum()} failures {fail[~old].sum()} upper {math.ceil(u[~old].sum() * 100) / 100:.2f} p {p[1]:.3e}")
    for (n, a), r in zip(X.items(), p[2:]): print(f"experiment {n} lower {a[:, 4].sum():.1f} upper {a[:, 5].sum():.1f} failures {(a[:, 1] != a[:, 2]).sum()} p {r:.3e}")
    cut = [0, .001, .01, .05, .1, .2, .3, 1.01]
    for a, b in zip(cut, cut[1:]):
        m = (q >= a) & (q < b); print(f"risk {a} {b} shots {m.sum()} kept {q[m].sum():.1f} upper {u[m].sum():.1f} failures {fail[m].sum()}")
    # dependence: residuals against the kept value, centred on the ratio counted / predicted of the experiment
    E = [((a[:, 1] != a[:, 2]).astype(float), np.minimum(a[:, 6] * (a[:, 1] != a[:, 2]).sum() / a[:, 6].sum(), 1)) for a in X.values()]
    rng = np.random.default_rng(3)
    for B in (2, 10, 50, 250, 500, 2500):
        if all(len(f) % B == 0 for f, _ in E):
            null = []
            for _ in range(500):
                o = [rng.permutation(len(f)) for f, _ in E]; null.append(ratio([(f[i], g[i]) for (f, g), i in zip(E, o)], B))
            print(f"block {2 * B} ratio {ratio(E, B):.3f} random [{np.quantile(null, .025):.3f}, {np.quantile(null, .975):.3f}]")
