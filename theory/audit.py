"""Audit of further statements with paper proofs only.

    python theory/audit.py few CASES SEED      boxes in which few weights are uncertain: the tree of the proof, given to the Lean checker
    python theory/audit.py bends CASES SEED    a leaf serves at most three neighbouring pieces of a shortest-path function
    python theory/audit.py planar CASES SEED   the reduction keeps planarity and the degree bound

`few` uses the packings that the proof speaks of: whole multiplicities, all other weights doubled, decided mechanisms so heavy that they do not count.
"""
import itertools
import random
import sys
import tempfile
from fractions import Fraction
from pathlib import Path

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, linprog, milp

ROOT = Path(__file__).resolve().parent.parent
sys.path[:0] = [str(ROOT / "tests"), str(ROOT / "python")]
import qectool as q  # noqa: E402
import test_branch as tb  # noqa: E402


class Matching(tb.Case):
    """A random matching model: one observable, edges between detectors, to b0 (no flip), to b1 (flip) or between the boundaries."""

    def __init__(self, r, k):
        self.m, self.k, self.n = r.randint(1, 4), 1, r.randint(max(3, k), 8)
        flip = 1 << self.m
        pairs = [1 << a | 1 << b for a in range(self.m) for b in range(a)]
        ends = [1 << a for a in range(self.m)] + [1 << a | flip for a in range(self.m)] + [flip]
        self.col = [r.choice(pairs + ends + ends) for _ in range(self.n)]
        self.lo = [2 * r.choice([0, 0, 1, 2, 5]) for _ in range(self.n)]
        self.free = r.sample(range(self.n), k)
        self.hi = [x + (2 * r.randint(1, 6) if j in self.free else 0) for j, x in enumerate(self.lo)]
        self.all = [0] * (1 << self.n)
        for f in range(1, 1 << self.n):
            j = f.bit_length() - 1
            self.all[f] = self.all[f ^ (1 << j)] ^ self.col[j]
        self.target = self.all[r.randrange(1 << self.n)]
        same = [f for f, a in enumerate(self.all) if (a ^ self.target) & (flip - 1) == 0]
        self.inside = [f for f in same if self.all[f] == self.target]
        self.outside = [f for f in same if self.all[f] != self.target]


def whole_packing(c, target, cap):
    """A best packing with whole multiplicities, by integer programming over all odd row sets."""
    rows = range(c.m + 1)
    sets = [u for n in range(1, c.m + 2) for u in itertools.combinations(rows, n) if sum(target >> i & 1 for i in u) % 2]
    if not sets:
        return []
    touch = np.array([[sum(x >> i & 1 for i in u) % 2 for u in sets] for x in c.col], dtype=float)
    top = max(cap)
    res = milp(-np.ones(len(sets)), integrality=np.ones(len(sets)), bounds=Bounds(0, top), constraints=LinearConstraint(touch, -np.inf, np.array(cap, dtype=float)))
    assert res.success
    return [(int(v), u) for v, u in zip(np.round(res.x).astype(int), sets) if v]


def few(cases, r):
    """The tree of the proof branches on exactly the uncertain mechanisms."""
    done = empty = 0
    with tempfile.TemporaryDirectory() as t:
        while done < cases:
            k = r.randint(0, 3)
            c = Matching(r, k)
            if not c.inside or not c.outside or c.margin() <= 0:
                continue
            big = sum(c.hi) + 1

            def tree(todo, a, b):
                nonlocal empty
                if todo:
                    j, *rest = todo
                    return tree(rest, a | 1 << j, b) + tree(rest, a, b | 1 << j) + [f"b {j}"]
                corner = [c.lo[j] if a >> j & 1 or j not in c.free else c.hi[j] for j in range(c.n)]
                w = min(c.inside, key=lambda f: c.sum(corner, f))
                empty += not any(f & a == a and f & b == 0 for f in c.outside)
                own = [c.hi[j] if w >> j & 1 else c.lo[j] for j in range(c.n)]
                pack = whole_packing(c, c.target ^ c.all[a] ^ (1 << c.m), [big if (a | b) >> j & 1 else own[j] for j in range(c.n)])
                return ["w " + q._counted([j for j in range(c.n) if w >> j & 1]),
                        "o P " + " ".join([str(len(pack))] + [f"{y} {q._counted(u)}" for y, u in pack])]

            lines = tree(c.free, 0, 0)
            got = tb.verdict(Path(t), c, ["branch 1"] + lines)
            assert got == ["correct", "1"], (c.__dict__, lines, got)
            done += 1
    print(f"few: {done} decisions that hold, all trees with 2^k leaves accepted; {empty} leaves that no outside fault reaches")


def bends(cases, r):
    """Shortest paths with weights a + b x on 0 <= x <= 1: outside faults are the same paths plus delta."""
    done = pairs = 0
    most = 0
    while done < cases:
        lines = sorted({(r.randint(0, 40), r.randint(-40, 40)) for _ in range(r.randint(4, 14))})
        value = lambda l, x: l[0] + l[1] * x
        cuts = {Fraction(0), Fraction(1)}
        for (a, b), (c, d) in itertools.combinations(lines, 2):
            if b != d and 0 < Fraction(c - a, b - d) < 1:
                cuts.add(Fraction(c - a, b - d))
        cuts = sorted(cuts)
        f = lambda x: min(value(l, x) for l in lines)
        pieces = []
        for x, y in zip(cuts, cuts[1:]):
            l = min(lines, key=lambda l: value(l, (x + y) / 2))
            if not pieces or pieces[-1] != l:
                pieces.append(l)
        n = len(pieces) - 1
        if n < 3:
            continue
        at = [Fraction(q_[0] - p[0], p[1] - q_[1]) for p, q_ in zip(pieces, pieces[1:])]
        gap = []
        for x, y, z in zip(at, at[1:], at[2:]):
            gap.append(f(y) - (f(x) + (f(z) - f(x)) * (y - x) / (z - x)))
        delta = min(gap)
        assert delta > 0
        A = np.array([[float(value(l, x)) for l in lines] for x in (0, 1)])
        serves = lambda S: linprog([0.0] * len(lines) + [-1.0], np.c_[A, np.ones(2)], [min(float(value(pieces[i], x) + delta) for i in S) for x in (0, 1)],
                                   [[1.0] * len(lines) + [0.0]], [1.0], bounds=[(0, None)] * len(lines) + [(None, None)])
        for i in range(n + 1):
            for j in range(i + 1, n + 1):
                slack = -serves((i, j)).fun
                pairs += 1
                if slack > 1e-9:
                    most = max(most, j - i)
                    assert j - i < 3, (lines, i, j)
        done += 1
    print(f"bends: {done} functions, {pairs} pairs of pieces, a common leaf only for pieces at distance at most {most}")


def planar(cases, r):
    import networkx as nx
    done = 0
    while done < cases:
        n = r.randint(4, 9)
        arcs = [(a, b) for a in range(n) for b in range(a + 1, n) if r.random() < 0.5]
        r.shuffle(arcs)
        G, deg = nx.Graph(), [0] * n
        for a, b in arcs:
            if deg[a] < 3 and deg[b] < 3:
                G.add_edge(a, b)
                if nx.check_planarity(G)[0]:
                    deg[a] += 1; deg[b] += 1
                else:
                    G.remove_edge(a, b)
        D = nx.DiGraph([tuple(sorted(e)) for e in G.edges])
        if 0 not in D or n - 1 not in D or not nx.has_path(D, 0, n - 1):
            continue
        keep = (nx.descendants(D, 0) | {0}) & (nx.ancestors(D, n - 1) | {n - 1})
        D = D.subgraph(keep)
        a, c = r.choice(list(D.edges))
        H = nx.Graph(e for e in D.edges if e != (a, c))
        # b0 and b1 are single vertices; the other pieces of the subdivided edges do not matter for planarity or degrees above 2
        H.add_edge(a, "b1"); H.add_edge(c, "b0")
        assert nx.check_planarity(H)[0] and all(H.degree(v) <= 3 for v in keep)
        H.add_edge("b0", "b1")
        assert nx.check_planarity(H)[0]     # both boundaries lie on one common face
        done += 1
    print(f"planar: {done} networks")


if __name__ == "__main__":
    {"few": few, "bends": bends, "planar": planar}[sys.argv[1]](int(sys.argv[2]), random.Random(int(sys.argv[3])))
