"""Certificates for error models with arbitrary mechanisms (hyperedges), from linear programming.

For matchable models `certify` builds an optimal packing with a matching algorithm. Here the packing is found by cutting planes: the
linear program  min w.x, sum of x over the mechanisms that row set U cuts >= 1  is started with the fired detectors as row sets.
Further row sets come from Gaussian elimination ordered by the current solution (rows of the reduced system whose right-hand side is
odd and that the solution violates). The dual values are the packing; they are rounded to integers and repaired exactly.

Nothing here is trusted. The method is not complete: the program can end below the weight of the lightest fault.
"""
from __future__ import annotations

import time

import highspy
import numpy as np

import qectool as q


def matrix(model: q.Model) -> tuple[np.ndarray, np.ndarray]:
    """[H ; L] and the integer weights."""
    A = np.zeros((model.m + model.k, len(model.mechs)), dtype=np.uint8)
    for j, e in enumerate(model.mechs):
        A[list(e.dets), j] = 1
        A[[model.m + o for o in e.obs], j] = 1
    return A, np.array([e.weight for e in model.mechs], dtype=np.int64)


def eliminate(S, b):
    """Row-reduce S, taking pivots from left to right. Returns the reduced rows, right-hand sides and row combinations."""
    m, n = S.shape
    M = np.hstack([S, b[:, None], np.eye(m, dtype=np.uint8)])
    r = 0
    for j in range(n):
        z = np.flatnonzero(M[r:, j])
        if not len(z):
            continue
        if z[0]:
            M[[r, r + z[0]]] = M[[r + z[0], r]]
        t = np.flatnonzero(M[:, j])
        M[t[t != r]] ^= M[r]
        r += 1
        if r == m:
            break
    return M[:, :n], M[:, n], M[:, n + 1:]


def rank2(A):
    """Rank modulo 2."""
    R, _, _ = eliminate(A.astype(np.uint8), np.zeros(len(A), dtype=np.uint8))
    return int(R.any(axis=1).sum())


class Packing:
    def __init__(self, A, w, b, seed=0):
        self.A, self.w, self.b, self.sets, self.known = A, w, b, [], set()
        self.rng = np.random.default_rng(seed)
        self.scale = 1 / max(1.0, float(np.median(w)))
        self.lp = highspy.Highs()
        self.lp.silent()
        self.lp.setOptionValue("threads", 1)
        n = len(w)
        self.lp.addVars(n, np.zeros(n), np.full(n, highspy.kHighsInf))
        self.lp.changeColsCost(n, np.arange(n, dtype=np.int32), w * self.scale)
        for i in np.flatnonzero(b):
            u = np.zeros(len(b), dtype=np.uint8)
            u[i] = 1
            self.add(u)

    def add(self, u):
        key = u.tobytes()
        if key in self.known:
            return 0
        self.known.add(key)
        r = np.flatnonzero(u.astype(np.int64) @ self.A % 2)
        self.lp.addRow(1, highspy.kHighsInf, len(r), r.astype(np.int32), np.ones(len(r)))
        self.sets.append((u, r))
        return 1

    def purge(self, activity):
        """Drop row sets that the current solution satisfies with room to spare."""
        out = np.flatnonzero((self.dual < 1e-12) & (activity > 1 + 1e-7))
        if len(out) < 50:
            return
        self.lp.deleteRows(len(out), out.astype(np.int32))
        gone = set(out.tolist())
        for i in out:
            self.known.discard(self.sets[i][0].tobytes())
        self.sets = [s for i, s in enumerate(self.sets) if i not in gone]
        self.dual = np.delete(self.dual, out)

    def solve(self, target=None, seconds=10.0, most=60):
        """Raise the bound until it exceeds `target`, no violated row set is found, or time is up. Returns bound and LP solution."""
        x, v, last, end = np.zeros(len(self.w)), 0.0, -1.0, time.process_time() + seconds
        while self.sets:
            self.lp.run()
            x = np.array(self.lp.getSolution().col_value)
            v = self.lp.getInfo().objective_function_value / self.scale
            self.dual = np.array(self.lp.getSolution().row_dual)
            if target is not None and v > target + 2 * len(self.sets) + 2:
                break
            if time.process_time() > end:
                break
            if v > last + 1e-6 / self.scale:       # only after progress, so that the method cannot cycle
                self.purge(np.array(self.lp.getSolution().row_value))
                last = v
            found = []
            # Only mechanisms in the support of x matter for a violation. A few others are added for variety.
            used = np.flatnonzero(x > 1e-9)
            for noise in (0, 1e-3, 0.1, 0.3):
                cols = used if not noise else np.concatenate([used, self.rng.integers(0, len(x), len(self.b))])
                cols = cols[np.argsort(-x[cols] + noise * self.rng.random(len(cols)), kind="stable")]
                R, c, U = eliminate(self.A[:, cols], self.b)
                z = x[cols]
                if noise:
                    z = z * np.isin(np.arange(len(cols)), np.unique(cols, return_index=True)[1])      # count repeats once
                odd, even = np.flatnonzero(c), np.flatnonzero(c == 0)
                for i in odd:
                    row, u = R[i].copy(), U[i].copy()
                    best = row @ z
                    while not noise and len(even):       # greedy improvement by even rows
                        d = (R[even] ^ row) @ z
                        k = d.argmin()
                        if d[k] >= best - 1e-9:
                            break
                        row ^= R[even[k]]; u ^= U[even[k]]; best = d[k]
                    if best < 1 - 1e-6:
                        found.append((best, u))
            found.sort(key=lambda f: f[0])
            if not sum(self.add(u) for _, u in found[:most]):
                break
        return v, x

    def integral(self):
        """Integer multiplicities that respect every weight exactly, and their total."""
        if not self.sets:
            return [], 0
        y = np.floor(self.dual / self.scale + 1e-4).astype(np.int64).clip(0)
        load = np.zeros(len(self.w), dtype=np.int64)
        for (_, r), a in zip(self.sets, y):
            load[r] += a
        for i in np.argsort(y):
            r = self.sets[i][1]
            over = min(int((load[r] - self.w[r]).max(initial=0)), int(y[i]))
            if over > 0:
                y[i] -= over; load[r] -= over
        self.load = load
        assert (load <= self.w).all()
        return [(int(a), np.flatnonzero(u).tolist()) for (u, _), a in zip(self.sets, y) if a], int(y.sum())


def lightest(A, w, b, load, bound, limit=20.0):
    """A lightest fault by integer programming, or the best one found in `limit` seconds. A fault within `slack` of the bound uses only mechanisms with w - load <= slack."""
    m, n = A.shape
    slack = max(int(np.median(w)) // 2, 1)
    while True:
        cols = np.flatnonzero(w - load <= slack)
        h = highspy.Highs()
        h.silent()
        h.setOptionValue("threads", 1); h.setOptionValue("mip_rel_gap", 0.0); h.setOptionValue("time_limit", limit)
        scale = 1 / max(1.0, float(np.median(w)))
        k = len(cols)
        S = A[:, cols]
        h.addVars(k + m, np.zeros(k + m), np.r_[np.ones(k), S.sum(1) // 2].astype(float))
        h.changeColsCost(k + m, np.arange(k + m, dtype=np.int32), np.r_[w[cols] * scale, np.zeros(m)])
        h.changeColsIntegrality(k + m, np.arange(k + m, dtype=np.int32), np.array([highspy.HighsVarType.kInteger] * (k + m)))
        for i in range(m):
            r = np.flatnonzero(S[i])
            h.addRow(float(b[i]), float(b[i]), len(r) + 1, np.r_[r, k + i].astype(np.int32), np.r_[np.ones(len(r)), -2.0])
        h.run()
        st, done = h.getModelStatus(), h.getInfo().primal_solution_status == highspy.SolutionStatus.kSolutionStatusFeasible
        if done and st in (highspy.HighsModelStatus.kOptimal, highspy.HighsModelStatus.kTimeLimit):
            x = np.zeros(n, dtype=np.int64)
            x[cols] = np.round(np.array(h.getSolution().col_value)[:k]).astype(np.int64)
            assert ((A.astype(np.int64) @ x) % 2 == b).all()
            v = int(w @ x)
            if v - bound <= slack or len(cols) == n or st == highspy.HighsModelStatus.kTimeLimit:
                return x, v
            slack = v - bound
        elif len(cols) == n:
            return None, None
        else:
            slack *= 4


def solve(A, w, b, target=None, seconds=10.0, fault=True, limit=20.0):
    """Packing, its value, a fault of the system A e = b, its weight, and the load of the packing on every mechanism.

    The fault is a lightest one unless the search was cut short after `limit` seconds. There is none if it was not asked for, if the
    packing already exceeds `target`, or if the linear program does not give one and `limit` is 0."""
    p = Packing(A, w, b)
    v, x = p.solve(target, seconds)
    items, value = p.integral()
    load = getattr(p, "load", np.zeros(len(w), dtype=np.int64))
    if not fault or (target is not None and value > target):
        return items, value, None, None, load
    e = np.round(x).astype(np.int64)
    if ((A.astype(np.int64) @ e) % 2 == b).all() and int(w @ e) - value <= 2 * len(p.sets) + 2:
        return items, value, e, int(w @ e), load
    e, weight = lightest(A, w, b, load, value, limit) if limit else (None, None)
    return items, value, e, weight, load


def packing_text(items):
    return " ".join(["P", str(len(items))] + [f"{y} {len(u)} " + " ".join(map(str, u)) for y, u in items])


def hypergraph(dem, step: str) -> q.Model:
    """Model with all mechanisms as they are, equal ones merged as independent events."""
    from decimal import Decimal
    prob: dict[tuple, Decimal] = {}
    for ins in dem.flattened():
        if ins.type != "error":
            continue
        d, o, p = set(), set(), Decimal(ins.args_copy()[0])
        for t in ins.targets_copy():
            if not t.is_separator():
                (d if t.is_relative_detector_id() else o).symmetric_difference_update({t.val})
        if d or o:
            key = (tuple(sorted(d)), tuple(sorted(o)))
            r = prob.get(key, Decimal(0))
            prob[key] = p * (1 - r) + r * (1 - p)
    return q.Model(dem.num_detectors, dem.num_observables,
                   tuple(q.Mechanism(d, o, q.quantise(p, Decimal(step))) for (d, o), p in sorted(prob.items()) if p))


def fault_text(e):
    f = np.flatnonzero(e)
    return " ".join(map(str, [len(f), *f]))
