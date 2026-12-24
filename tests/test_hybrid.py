"""Rerouting leaves against brute force."""
import random
import sys
from pathlib import Path

sys.path[:0] = [str(Path(__file__).resolve().parent.parent / "python"), str(Path(__file__).resolve().parent)]
import reroute  # noqa: E402

import test_branch as tb  # noqa: E402


class Graph(tb.Case):
    """A random box on a graph with two boundaries. Parallel mechanisms, zero weights and mechanisms between the boundaries occur."""

    def __init__(self, r, fired):
        self.m, self.k, self.n = r.randint(max(2, fired), 5), 1, r.randint(4, 9)
        flip = 1 << self.m
        inner = [1 << a | 1 << b for a in range(self.m) for b in range(a)]
        outer = [1 << a | x for a in range(self.m) for x in (0, flip)] + [flip]
        self.col = [r.choice(r.choice((inner, inner, outer))) for _ in range(self.n)]
        self.lo = [r.randint(0, 9) for _ in range(self.n)]
        self.hi = [x + r.choice([0, 0, 1, 3, 9]) for x in self.lo]
        self.all = [0] * (1 << self.n)
        for f in range(1, 1 << self.n):
            j = f.bit_length() - 1
            self.all[f] = self.all[f ^ (1 << j)] ^ self.col[j]
        self.fired = sorted(r.sample(range(self.m), fired))
        self.flip = r.random() < 0.5
        self.target = sum(1 << d for d in self.fired) | (flip if self.flip else 0)
        same = [f for f, a in enumerate(self.all) if (a ^ self.target) & (flip - 1) == 0]
        self.inside = [f for f in same if self.all[f] == self.target]
        self.outside = [f for f in same if self.all[f] != self.target]


def test_one_fired_detector(tmp_path):
    """A single rerouting leaf proves exactly the true margin."""
    r = random.Random(31)
    count = [0, 0]
    while min(count) < 150:
        c = Graph(r, 1)
        if not c.inside or not c.outside:
            continue
        found = reroute.certificate(c.model(c.lo), c.model(c.hi), c.fired, c.flip)
        assert (found is not None) == (c.margin() > 0), c.__dict__
        count[c.margin() > 0] += 1
        if found:
            gap, line = found
            assert gap == c.margin()
            assert tb.verdict(tmp_path, c, [f"branch {gap}", line]) == ["correct", str(gap)]
            assert tb.verdict(tmp_path, c, [f"branch {gap + 1}", line]) == ["rejected"]


def test_more_fired_detectors(tmp_path):
    """Sound for any number of fired detectors, and accepted below a split."""
    r = random.Random(32)
    one = below = refused = 0
    while one < 60 or below < 60:
        c = Graph(r, r.randint(2, 4))
        if not c.inside or not c.outside:
            continue
        lo, hi = c.model(c.lo), c.model(c.hi)
        found = reroute.certificate(lo, hi, c.fired, c.flip)
        if found:
            gap, line = found
            assert gap <= c.margin()
            assert tb.verdict(tmp_path, c, [f"branch {gap}", line]) == ["correct", str(gap)]
            one += 1
        j = r.randrange(c.n)
        parts = [reroute.certificate(lo, hi, c.fired, c.flip, [j], []), reroute.certificate(lo, hi, c.fired, c.flip, [], [j])]
        if all(parts):
            gap = min(g for g, _ in parts)
            assert gap <= c.margin()
            assert tb.verdict(tmp_path, c, [f"branch {gap}", *(x for _, x in parts), f"b {j}"]) == ["correct", str(gap)]
            below += 1
            # certificates with changed numbers are refused or still right
            for _ in range(3):
                x = parts[0][1].split()
                i = r.randrange(1, len(x)); x[i] = str(max(0, int(x[i]) + r.choice([-2, -1, 1, 2, 5])))
                got = tb.verdict(tmp_path, c, [f"branch {gap + 1}", " ".join(x), parts[1][1], f"b {j}"])
                assert got[0] == "rejected" or int(got[1]) <= c.margin()
                refused += got[0] == "rejected"
    assert refused > 50


def test_mixed_leaves(tmp_path):
    """One leaf with a packing, one with rerouting."""
    r = random.Random(33)
    done = 0
    while done < 40:
        c = Graph(r, r.randint(1, 2))
        if not c.inside or not c.outside or c.margin() <= 0:
            continue
        j = r.randrange(c.n)
        a = reroute.certificate(c.model(c.lo), c.model(c.hi), c.fired, c.flip, [j], [])
        if not a:
            continue
        gap = min(a[0], c.margin())
        b = tb.tree(c, gap, r, 0, 1 << j)
        assert tb.verdict(tmp_path, c, [f"branch {gap}", a[1], *b, f"b {j}"]) == ["correct", str(gap)]
        done += 1
