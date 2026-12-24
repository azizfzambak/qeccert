"""References that share no code with the matching decoder or the certificate generator.

    python independent.py ilp OUT.json D P SHOTS      class minima by integer programming (HiGHS)
    python independent.py hyper OUT.json MODELS       hyperedges and two observables, certificates by integer programming

`ilp` solves  min w x  with  [H; L] x = b mod 2  for both classes and compares with the checked certificates.
`hyper` asks how often parity packings close the gap where matching theory gives no guarantee: for random small
models it finds the best integral packing over all row combinations, lets the checker verify it, and compares
the verdict with brute force.
"""
import itertools
import json
import random
import sys
import tempfile
from collections import Counter
from pathlib import Path

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import csr_matrix, hstack, identity

import qectool as q


def ilp(d, p, n):
    model = q.graphlike(q.memory(d, p))
    dets, _ = q.sample(q.memory(d, p), n, 23)
    N, R = len(model.mechs), model.m + 1
    A = np.zeros((R, N))
    for j, e in enumerate(model.mechs):
        A[[*e.dets, *(model.m + o for o in e.obs)], j] = 1
    w = np.array([e.weight for e in model.mechs], dtype=float)
    M = hstack([csr_matrix(A), -2 * identity(R)]).tocsr()
    cost = np.r_[w, np.zeros(R)]
    with tempfile.TemporaryDirectory() as t:
        out = Path(t)
        fired, pred, wit = q.decode(model, dets)
        q.write_inputs(out, model, fired, pred, wit); q.certify(out)
        ver = q.verdicts(q.check(out)[1])
    bad = 0
    for s, y, v in zip(dets, pred, ver):
        best = []
        for c in (0, 1):
            b = np.r_[s.astype(float), c]
            r = milp(cost, constraints=LinearConstraint(M, b, b), integrality=np.ones(N + R),
                     bounds=Bounds(0, np.r_[np.ones(N), np.full(R, np.inf)]), options=dict(mip_rel_gap=0))
            if r.status != 0:
                raise SystemExit(f"integer program not solved: {r.message}")
            best.append(round(r.fun))
        own, other = best[len(y)], best[1 - len(y)]
        want = ["correct", other, own] if own < other else ["wrong", other, own] if other < own else ["radius", other]
        bad += [v[0], *map(int, v[1:len(want)])] != want
    return dict(d=d, p=p, shots=n, integer_programs=2 * n, differences=bad)


def packing(A, w, b):
    """Best integral parity packing for A x = b (mod 2): value and list of (rows, multiplicity)."""
    combos = [u for u in itertools.product((0, 1), repeat=len(A)) if np.dot(u, b) % 2]
    if not combos:
        return []            # b = 0: only the trivial bound
    S = np.array([np.dot(u, A) % 2 for u in combos], dtype=float).reshape(len(combos), -1).T
    if any(not S[:, i].any() for i in range(len(combos))):
        i = next(i for i in range(len(combos)) if not S[:, i].any())
        return [(combos[i], 2 * int(sum(w)) + 2)]        # the class is empty; any value is proven
    r = milp(-np.ones(len(combos)), constraints=LinearConstraint(S, -np.inf, w), integrality=np.ones(len(combos)), bounds=Bounds(0, np.inf))
    return [(u, round(y)) for u, y in zip(combos, r.x) if round(y)]


def line(key, P, rows):
    t = " ".join(f"{y} {sum(u)} " + " ".join(str(rows[i]) for i, x in enumerate(u) if x) for u, y in P)
    return f"{key} P {len(P)} {t}".rstrip()


def hyper(count):
    r = random.Random(5)
    res, exact, bounded = Counter(), 0, 0
    for _ in range(count):
        m, k, n = r.randint(2, 4), 2, r.randint(4, 9)
        A = np.zeros((m + k, n), dtype=int)
        for j in range(n):
            A[r.sample(range(m), r.randint(1, min(4, m))), j] = 1
            A[m:, j] = [r.random() < 0.4 for _ in range(k)]
        w = np.array([2 * r.randint(1, 6) for _ in range(n)])
        X = np.array(list(itertools.product((0, 1), repeat=n)))
        rows, W = X @ A.T % 2, X @ w
        best = {}
        for b, y in zip(map(tuple, rows), W):
            best[b] = min(int(y), best.get(b, 10**9))
        synd = sorted({b[:m] for b in best})
        s = synd[r.randrange(len(synd))]
        own_class = r.choice([b[m:] for b, y in best.items() if b[:m] == s])
        own = best[s + own_class]
        other = min([y for b, y in best.items() if b[:m] == s and b[m:] != own_class], default=None)
        ex = lambda ok, y: next(x for x, b, z in zip(X, map(tuple, rows), W) if b[:m] == s and ok(b[m:]) and z == y)
        parts = ["w " + " ".join(map(str, [int(v.sum()), *np.flatnonzero(v)])) for v in [ex(lambda c: c == own_class, own)]]
        for i in range(k):
            b = np.array([*s, 1 - own_class[i]])
            parts.append(line("o", packing(A[[*range(m), m + i]], w, b), [*range(m), m + i]))
        if other is not None and other < own:
            v = ex(lambda c: c != own_class, other)
            parts.append("c " + " ".join(map(str, [int(v.sum()), *np.flatnonzero(v)])))
            parts.append(line("a", packing(A, w, np.array([*s, *own_class])), range(m + k)))
        mechs = tuple(q.Mechanism(tuple(map(int, np.flatnonzero(A[:m, j]))), tuple(map(int, np.flatnonzero(A[m:, j]))), int(w[j])) for j in range(n))
        with tempfile.TemporaryDirectory() as t:
            out = Path(t)
            q.write_inputs(out, q.Model(m, k, mechs), [[i for i in range(m) if s[i]]], [[i for i in range(k) if own_class[i]]], None)
            head = f"qeccert 1\ndem {q.sha(out / 'model.dem')}\nshots {q.sha(out / 'shots.txt')}\nshot 0\n"
            (out / "cert.txt").write_text(head + "\n".join(parts) + "\nend\n", encoding="utf-8", newline="\n")
            code, text, err = q.check(out)
        if code:
            raise SystemExit(f"checker exit {code}: {err or text}")
        v = q.verdicts(text)[0]
        truth = "correct" if other is None or own < other else "wrong" if other < own else "tie"
        res[truth, v[0]] += 1
        exact += list(map(int, v[1:3])) == [other, own] if other is not None and v[0] != "radius" else v[0] == "radius" and int(v[1]) == other
        bounded += other is not None
        if (v[0] == "correct" and truth != "correct") or (v[0] == "wrong" and truth != "wrong"):
            res["false", "verdict"] += 1
    false = res.pop(("false", "verdict"), 0)
    return dict(models=count, observables=2, verdicts={f"{a}: {b}": c for (a, b), c in sorted(res.items())}, false_verdicts=false,
                both_classes_possible=bounded, bounds_equal_minima=exact)


if __name__ == "__main__":
    mode, out, *a = sys.argv[1:]
    r = ilp(int(a[0]), float(a[1]), int(a[2])) if mode == "ilp" else hyper(int(a[0]))
    Path(out).write_text(json.dumps(r, indent=1), encoding="utf-8", newline="\n")
    print(json.dumps(r))
