"""Several observables, with packings from linear programming: toric code and a bivariate bicycle code.

    python multi.py OUT.json CODE ROUNDS P SHOTS SEED SECONDS

CODE is `toric L` written as toric5, or bb72, the [[72,12,6]] code of arXiv:2308.07915. The noise is phenomenological: every data
qubit flips with probability P before each of ROUNDS rounds, every outcome of a check flips with probability P except in the last
round; ROUNDS = 1 is the code-capacity model. All 2^k classes are covered: for each observable i there is one packing against the
faults that predict bit i differently, and the smallest value counts. SECONDS limits the linear program for each packing.

The prediction is the class of the fault found by integer programming without any condition on the observables.
"""
import json
import sys
import time
from pathlib import Path

import numpy as np

import hyper
import qectool as q
from hyper_audit import run_checker

STEP = "0.000001"


def kernel(A):
    """Basis of the kernel modulo 2, as rows."""
    A = A.copy() % 2
    m, n = A.shape
    piv, r = [], 0
    for j in range(n):
        z = np.flatnonzero(A[r:, j]) if r < m else []
        if not len(z):
            continue
        A[[r, r + z[0]]] = A[[r + z[0], r]]
        t = np.flatnonzero(A[:, j]); A[t[t != r]] ^= A[r]
        piv.append(j); r += 1
    free = [j for j in range(n) if j not in piv]
    K = np.zeros((len(free), n), dtype=np.uint8)
    for i, j in enumerate(free):
        K[i, j] = 1
        K[i, piv] = A[:len(piv), j]
    return K


def rank(A):
    return A.shape[1] - len(kernel(A))


def code(name):
    """Check matrices of the two types; faults of one type are detected by the first."""
    if name.startswith("toric"):
        L = int(name[5:]); l, m, a, b = L, L, [(0, 0), (1, 0)], [(0, 0), (0, 1)]
    elif name == "bb72":
        l, m, a, b = 6, 6, [(3, 0), (0, 1), (0, 2)], [(0, 3), (1, 0), (2, 0)]
    else:
        raise ValueError("unknown code")
    def poly(ts):
        M = np.zeros((l * m, l * m), dtype=np.uint8)
        for x, y in ts:
            for i in range(l):
                for j in range(m):
                    M[i * m + j, (i + x) % l * m + (j + y) % m] ^= 1
        return M
    A, B = poly(a), poly(b)
    return np.hstack([A, B]), np.hstack([B.T, A.T])


def logicals(H, G):
    """Rows that commute with everything H detects trivially: a basis of ker G modulo the rows of H."""
    basis, out = [r for r in H], []
    r = rank(H)
    for v in kernel(G):
        s = rank(np.array(basis + [v]))
        if s > r:
            basis.append(v); out.append(v); r = s
    return np.array(out)


def build(name, rounds, p):
    H, G = code(name)       # H detects the faults considered; faults equal to rows of G are trivial
    assert not (H.astype(int) @ G.T % 2).any()
    L = logicals(H, G)
    m, n = H.shape
    from decimal import Decimal
    w = q.quantise(Decimal(str(p)), Decimal(STEP))
    mechs = []
    for t in range(rounds):
        for j in range(n):
            mechs.append(q.Mechanism(tuple(int(t * m + i) for i in np.flatnonzero(H[:, j])), tuple(np.flatnonzero(L[:, j]).tolist()), w))
        if t + 1 < rounds:
            mechs += [q.Mechanism((t * m + i, (t + 1) * m + i), (), w) for i in range(m)]
    return q.Model(rounds * m, len(L), tuple(mechs))


def main(out_file, name, rounds, p, shots, seed, seconds):
    model = build(name, int(rounds), float(p))
    A, w = hyper.matrix(model)
    m, k = model.m, model.k
    rng = np.random.default_rng(int(seed))
    faults = []
    while len(faults) < int(shots):
        f = (rng.random(len(w)) < float(p)).astype(np.int64)
        if (A[:m] @ f % 2).any():
            faults.append(f)
    fired, preds, certs, rows = [], [], [], []
    t0 = time.process_time()
    for f in faults:
        b = (A.astype(np.int64) @ f % 2).astype(np.uint8)
        syn, value, e, weight, _ = hyper.solve(A[:m], w, b[:m], seconds=float(seconds))
        cls = (A[m:].astype(np.int64) @ e % 2).astype(np.uint8)
        opp = []
        for i in range(k):
            sub = np.r_[np.arange(m), m + i]
            items, v, *_ = hyper.solve(A[sub], w, np.r_[b[:m], 1 - cls[i]].astype(np.uint8), target=weight, seconds=float(seconds), fault=False)
            opp.append(([(y, [m + i if r == m else r for r in u]) for y, u in items], v))
        fired.append(np.flatnonzero(b[:m]).tolist()); preds.append(np.flatnonzero(cls).tolist())
        certs.append(["w " + hyper.fault_text(e), "h " + hyper.packing_text(syn)] + ["o " + hyper.packing_text(o) for o, _ in opp])
        rows.append((weight, value, min(v for _, v in opp), int((cls != b[m:]).any())))
    used = time.process_time() - t0
    v, sec = run_checker(model, fired, preds, certs)
    W = np.array(rows, dtype=float)
    kinds = [x[0] for x in v]
    res = dict(code=name, rounds=int(rounds), p=float(p), seed=int(seed), shots=len(v), detectors=m, observables=k, mechanisms=len(w),
               largest_mechanism=max(len(e.dets) + len(e.obs) for e in model.mechs), fired_mean=round(float(np.mean([len(x) for x in fired])), 2),
               correct=kinds.count("correct"), correct_optimal=sum(x[-1] == "optimal" for x in v), radius=kinds.count("radius"),
               radius_with_bound_equal_to_weight=int(sum(k == "radius" and abs(r[2] - r[0]) < 1000 for k, r in zip(kinds, rows))),
               syndrome_bound_exact=int((W[:, 0] - W[:, 1] < 1000).sum()), logical_errors=int(W[:, 3].sum()),
               cpu_seconds_per_shot=round(used / len(v), 3), check_ms_per_shot=round(1000 * sec / len(v), 2))
    Path(out_file).write_text(json.dumps(res, indent=1), encoding="utf-8", newline="\n")
    print(json.dumps(res), flush=True)


if __name__ == "__main__":
    main(*sys.argv[1:])
