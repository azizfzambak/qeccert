"""Branch certificates against brute force on small models, hyperedges and two observables included."""
import itertools
import random
import sys
from pathlib import Path

import numpy as np
import pytest
from scipy.optimize import linprog

sys.path[:0] = [str(Path(__file__).resolve().parent.parent / "python"), str(Path(__file__).resolve().parent)]
import pm_duals  # noqa: E402
import qectool as q  # noqa: E402

import test_pipeline as tp  # noqa: E402

M = q.Mechanism


class Case:
    """A random box with one shot. Faults and row sets are bit masks."""

    def __init__(self, r):
        self.m, self.k, self.n = r.randint(1, 4), r.randint(1, 2), r.randint(3, 8)
        rows = self.m + self.k
        self.col = [r.randint(1, (1 << rows) - 1) for _ in range(self.n)]
        self.lo = [r.randint(0, 12) for _ in range(self.n)]
        self.hi = [x + r.choice([0, 1, 3, 9]) for x in self.lo]
        self.all = [0] * (1 << self.n)
        for f in range(1, 1 << self.n):
            j = f.bit_length() - 1
            self.all[f] = self.all[f ^ (1 << j)] ^ self.col[j]
        self.target = self.all[r.randrange(1 << self.n)]
        mask = (1 << self.m) - 1
        same = [f for f, a in enumerate(self.all) if (a ^ self.target) & mask == 0]
        self.inside = [f for f in same if self.all[f] == self.target]
        self.outside = [f for f in same if self.all[f] != self.target]

    def sum(self, w, f):
        return sum(w[j] for j in range(self.n) if f >> j & 1)

    def value(self, f, w):
        return self.sum(self.lo, f & ~w) - self.sum(self.hi, w & ~f)

    def margin(self):
        return min((max(self.value(f, w) for w in self.inside) for f in self.outside), default=None)

    def model(self, w):
        bits = lambda a, b, off: tuple(i - off for i in range(a, b) if self.c >> i & 1)
        out = []
        for self.c, x in zip(self.col, w):
            out.append(M(bits(0, self.m, 0), bits(self.m, self.m + self.k, self.m), x))
        return q.Model(self.m, self.k, tuple(out))


def packing(rows, target, col, cap):
    """A good packing of the odd sets among `rows` for the free mechanisms, rounded down to whole numbers."""
    sets = [u for n in range(1, len(rows) + 1) for u in itertools.combinations(rows, n) if sum(target >> i & 1 for i in u) % 2]
    if not sets:
        return []
    touch = np.array([[sum(c >> i & 1 for i in u) % 2 for u in sets] for c in col])
    keep = touch.any(axis=1)
    res = linprog(-np.ones(len(sets)), touch[keep], np.array(cap)[keep], bounds=[(0, 200)] * len(sets))
    y = np.floor(res.x + 1e-7).astype(int)
    return [(int(v), u) for v, u in zip(y, sets) if v]


def tree(c, gap, r, a=0, b=0, force=0):
    """Postfix lines of a tree for `gap`, which must not exceed the margin. `a` used, `b` unused mechanisms. The first `force` levels
    are split even if a leaf would do, so that leaves deep in the tree are tested too."""
    fits = [f for f in c.outside if f & a == a and f & b == 0]
    # the witness for the most dangerous outside fault of this branch
    w = max(c.inside, key=lambda w: min((c.value(f, w) for f in fits), default=0))
    names = [j for j in range(c.n) if w >> j & 1]
    corner = [c.hi[j] if w >> j & 1 else c.lo[j] for j in range(c.n)]
    big = sum(c.hi) + 1
    cap = [big if (a | b) >> j & 1 else corner[j] for j in range(c.n)]
    left = c.target ^ c.all[a]
    packs = [packing([*range(c.m), c.m + i], left ^ (1 << (c.m + i)), c.col, cap) for i in range(c.k)]
    if not force and c.sum(corner, w) + gap <= c.sum(corner, a) + min(sum(y for y, _ in p) for p in packs):
        return ["w " + q._counted(names)] + [
            "o P " + " ".join([str(len(p))] + [f"{y} {q._counted(u)}" for y, u in p]) for p in packs]
    free = [j for j in range(c.n) if not (a | b) >> j & 1]
    if not free:
        return ["d " + q._counted(names)]
    j = r.choice(free)
    return tree(c, gap, r, a | 1 << j, b, max(0, force - 1)) + tree(c, gap, r, a, b | 1 << j, max(0, force - 1)) + [f"b {j}"]


def verdict(tmp, c, lines):
    bit = lambda a, b: [i - a for i in range(a, b) if c.target >> i & 1]
    q.write_inputs(tmp, c.model(c.lo), [bit(0, c.m)], [bit(c.m, c.m + c.k)], None, c.model(c.hi))
    head = ["qeccert 1", "dem " + q.sha(tmp / "model.dem"), "shots " + q.sha(tmp / "shots.txt"), "upper " + q.sha(tmp / "upper.dem"), "shot 0"]
    (tmp / "cert.txt").write_text("\n".join(head + lines + ["end"]) + "\n", encoding="utf-8", newline="\n")
    code, out, err = q.check(tmp)
    assert code in (0, 1), err
    return out.splitlines()[0].split()[1:]


def test_accepts_exactly_the_true_margin(tmp_path):
    r = random.Random(11)
    done = leaves = 0
    while done < 250:
        c = Case(r)
        if not c.inside:
            continue
        g = c.margin()
        if g is not None and g <= 0:
            continue
        g = 7 if g is None else g
        lines = tree(c, g, r, force=done % 3)
        assert verdict(tmp_path, c, [f"branch {g}"] + lines) == ["correct", str(g)]
        if c.outside:
            assert verdict(tmp_path, c, [f"branch {g + 1}"] + lines) == ["rejected"]
        done += 1
        leaves += sum(x[0] == "w" for x in lines) > 1
    assert leaves > 20      # packings are used below the root as well


def test_no_tree_for_a_false_claim(tmp_path):
    """Trees made for one case and shown for another, with a claim above the true margin, are always refused."""
    r = random.Random(12)
    done = 0
    while done < 250:
        c = Case(r)
        if not c.inside or not c.outside:
            continue
        g = c.margin()
        claim = max(1, g + 1)
        c.outside = r.sample(c.outside, r.randint(0, len(c.outside) - 1))       # the author overlooks some faults
        limit = c.margin()
        lines = tree(c, min(claim, limit) if limit is not None else claim, r, force=done % 3)
        assert verdict(tmp_path, c, [f"branch {claim}"] + lines) == ["rejected"]
        done += 1


def test_malformed_trees(tmp_path):
    r = random.Random(13)
    c = Case(r)
    while not c.inside or not c.outside or c.margin() <= 0:
        c = Case(r)
    good = tree(c, 1, r)
    assert verdict(tmp_path, c, ["branch 1"] + good)[0] == "correct"
    for bad in (["branch 0"] + good, ["branch 1"], ["branch 1"] + good + good, ["branch 1"] + good + ["b 0"],
                ["branch 1"] + good + good + [f"b {c.n}"], ["branch x"] + good, ["branch 1"] + good + ["z 1"]):
        assert verdict(tmp_path, c, bad)[0] == "rejected"
    # the same mechanism decided twice
    assert verdict(tmp_path, c, ["branch 1"] + good + good + ["b 0"] + good + ["b 0"])[0] == "rejected"


def two_boundaries(r):
    """A connected model with both boundaries, so that both classes can explain every syndrome."""
    m = r.randint(3, 4)
    w = lambda: 2 * r.randint(0, 4)
    e = [M((a, a + 1), (), w()) for a in range(m - 1)] + [M((r.randrange(m),), (), w()), M((r.randrange(m),), (0,), w() + 10)]
    while len(e) < 9:
        a, b = sorted(r.sample(range(m), 2))
        e.append(r.choice([M((a, b), (), w()), M((a,), (), w()), M((a,), (0,), w() + 10)]))
    r.shuffle(e)
    return q.Model(m, 1, tuple(e))


@pytest.mark.skipif(not pm_duals.TOOL.exists(), reason="certifier/pm_duals is built separately, see scripts/build_pm_duals.sh")
def test_generator_settles_every_decision(tmp_path):
    """On small matchable models the generator proves every decision that holds and refutes every one that strictly fails."""
    r = random.Random(14)
    count = {}
    for t in range(120):
        lo = two_boundaries(r)
        # some weights exact, others very uncertain: single witnesses fail most often there
        hi = q.Model(lo.m, 1, tuple(M(e.dets, e.obs, e.weight + r.choice([0, 0, 8, 20])) for e in lo.mechs))
        shots = [(list(s), [0] * p) for s in sorted({s for s, _ in tp.brute(lo)}) for p in (0, 1)]
        out = tmp_path / str(t)
        q.write_inputs(out, lo, [s for s, _ in shots], [p for _, p in shots], None, hi)
        pm_duals.certify_robust(out, 500)
        code, text, err = q.check(out)
        assert code == 0, err or text
        trees = ["\nbranch " in x for x in (out / "cert.txt").read_text(encoding="utf-8").split("\nshot ")[1:]]
        for (s, p), v, tree_used in zip(shots, q.verdicts(text), trees, strict=True):
            key = tp.brute_box(lo, hi, s, len(p)), v[0], tree_used
            count[key] = count.get(key, 0) + 1
            if v[0] == "correct" and (exact := tp.exact_gap(lo, hi, s, len(p))) is not None:
                assert 0 < int(v[1]) <= exact
    print(count)
    assert not any(truth == "correct" and v != "correct" or truth in ("refutable", "wrong") and v not in ("refutable", "wrong") for truth, v, _ in count)
    assert sum(n for (_, _, tree_used), n in count.items() if tree_used) > 10


@pytest.mark.skipif(not pm_duals.TOOL.exists(), reason="certifier/pm_duals is built separately, see scripts/build_pm_duals.sh")
def test_generator_finds_every_strict_failure(tmp_path):
    """Also when it meets an exact tie first, or when the middle of the box favours the other class."""
    r = random.Random(2)
    open_ = refuted = 0
    for t in range(200):
        lo = two_boundaries(r)
        hi = q.Model(lo.m, 1, tuple(M(e.dets, e.obs, e.weight + 2 * r.choice([0, 3, 7, 13])) for e in lo.mechs))
        shots = [(list(s), [0] * p) for s in sorted({s for s, _ in tp.brute(lo)}) for p in (0, 1)]
        out = tmp_path / str(t)
        q.write_inputs(out, lo, [s for s, _ in shots], [p for _, p in shots], None, hi)
        pm_duals.certify_robust(out, 500)
        code, text, err = q.check(out)
        assert code == 0, err or text
        for (s, p), v in zip(shots, q.verdicts(text), strict=True):
            refuted += v[0] == "refutable"
            if v[0] == "undecided":
                open_ += 1
                assert tp.brute_box(lo, hi, s, len(p)) == "undecided"       # an exact tie
    assert open_ > 50 and refuted > 500


def test_hyperedge_generator(tmp_path):
    """The linear-programming search on small hyperedge models: accepted exactly on decisions that hold, unless it gives up."""
    import hyper_branch
    r = random.Random(15)
    count = {}
    while sum(count.values()) < 200:
        c = Case(r)
        if c.k != 1 or not c.inside or not c.outside:
            continue
        lo, hi = c.model(c.lo), c.model(c.hi)
        s = hyper_branch.Search(lo, hi, np.array([c.target >> i & 1 for i in range(c.m)], dtype=np.uint8), c.target >> c.m & 1, 300)
        lines, belief = s.run()
        got = verdict(tmp_path, c, lines)
        assert got[0] != "rejected"
        if got[0] == "correct":
            assert 0 < int(got[1]) <= c.margin()
        assert got[0] != "refutable" or c.margin() < 0
        key = "holds" if c.margin() > 0 else "fails" if c.margin() < 0 else "tie", got[0], s.leaves > 1
        count[key] = count.get(key, 0) + 1
    print(count)
    assert sum(n for (truth, got, _), n in count.items() if truth == "holds" and got == "correct") > 40
    assert not any(truth == "holds" and got != "correct" for truth, got, _ in count)


def fano(w8, scale):
    """Seven mechanisms of weight 2 whose odd row sets are the lines of the Fano plane, and one of weight `w8` that explains the shot alone."""
    rows = ["1110000", "1001100", "0101010", "1101001"]
    mechs = [M(tuple(i for i in range(4) if rows[i][j] == "1"), (0,) if rows[0][j] == "1" else (), 2 * scale) for j in range(7)]
    return q.Model(4, 1, (*mechs, M((0, 1, 2), (), int(w8 * scale))))


@pytest.mark.parametrize("w8, scale, one_leaf", [(5, 1, False), (5, 6, False), (5, 60, False), (4.5, 6, True)])
def test_fano_needs_a_tree(tmp_path, w8, scale, one_leaf):
    """One model with hyperedges in which the decision holds, but the best packing is lighter than every fault inside."""
    import hyper_branch
    m = fano(w8, scale)
    s = hyper_branch.Search(m, m, np.array([1, 1, 1, 0], dtype=np.uint8), 0, 300)
    lines, belief = s.run()
    q.write_inputs(tmp_path, m, [[0, 1, 2]], [[]], None, m)
    head = ["qeccert 1", *(f"{k} {q.sha(tmp_path / f)}" for k, f in (("dem", "model.dem"), ("shots", "shots.txt"), ("upper", "upper.dem"))), "shot 0"]
    (tmp_path / "cert.txt").write_text("\n".join([*head, *lines, "end", ""]), encoding="utf-8", newline="\n")
    code, out, err = q.check(tmp_path)
    print("leaves", s.leaves)
    assert code == 0 and belief == "holds" and out.split()[1] == "correct", err or out
    assert (s.leaves == 1) == one_leaf
    # the best value of any packing, by brute force over the odd row sets
    col = [sum(1 << d for d in e.dets) | (len(e.obs) << 4) for e in m.mechs]
    sets = [u for u in range(32) if (u & 0b10111).bit_count() % 2]
    A = np.array([[(u & c).bit_count() % 2 for u in sets] for c in col])
    best = -linprog(-np.ones(len(sets)), A, [e.weight for e in m.mechs]).fun
    assert abs(best - 14 * scale / 3) < 1e-6


@pytest.mark.parametrize("scale", [1, 2])
def test_refutation_in_a_box_needs_doubled_weights(tmp_path, scale):
    """Three fired detectors, all edges between them and one boundary of weight 1, and an edge of weight 0 to the other boundary. The fault
    outside weighs 1, every fault inside at least 2. Whole packings reach only 1, and with doubled weights 4, where 3 is needed."""
    edges = [((0, 1), ()), ((0, 2), ()), ((1, 2), ()), ((0,), ()), ((1,), ()), ((2,), ()), ((2,), (0,))]
    m = q.Model(3, 1, tuple(M(d, o, scale * (not o)) for d, o in edges))
    # the class "no flip": rows 0 to 2 are the detectors, which fired, and row 3 is the observable
    sets = [u for n in range(1, 5) for u in itertools.combinations(range(4), n) if sum(i < 3 for i in u) % 2]
    touch = [[j for j, (d, o) in enumerate(edges) if sum(i in u for i in (*d, *(3 + x for x in o))) % 2] for u in sets]
    caps, best, most = [e.weight for e in m.mechs], [], -1
    for y in itertools.product(range(scale + 1), repeat=len(sets)):
        if sum(y) > most and all(sum(n for n, t in zip(y, touch) if j in t) <= c for j, c in enumerate(caps)):
            best, most = [(n, u) for n, u in zip(y, sets) if n], sum(y)
    assert most == {1: 1, 2: 4}[scale]
    q.write_inputs(tmp_path, m, [[0, 1, 2]], [[]], None, m)
    head = ["qeccert 1", *(f"{k} {q.sha(tmp_path / f)}" for k, f in (("dem", "model.dem"), ("shots", "shots.txt"), ("upper", "upper.dem"))), "shot 0"]
    pack = "P " + " ".join([str(len(best))] + [f"{n} {q._counted(u)}" for n, u in best])
    assert q.packing_value(pack) == most
    (tmp_path / "cert.txt").write_text("\n".join([*head, "c 2 0 6", "a " + pack, "end", ""]), encoding="utf-8", newline="\n")
    code, out, err = q.check(tmp_path)
    assert out.split()[1] == ("wrong" if scale == 2 else "undecided"), err or out       # one model: failing is failing everywhere


@pytest.mark.skipif(not pm_duals.TOOL.exists(), reason="certifier/pm_duals is built separately, see scripts/build_pm_duals.sh")
def test_refutations_that_survive_rounding(tmp_path):
    """If `refuted_unrounded` says yes, the decision still fails strictly in the smallest box that the rounding allows."""
    from branch import refuted_unrounded
    r = random.Random(16)
    count, slack = {True: 0, False: 0}, 2
    for t in range(60):
        lo = two_boundaries(r)
        lo = q.Model(lo.m, 1, tuple(M(e.dets, e.obs, 4 * e.weight) for e in lo.mechs))
        hi = q.Model(lo.m, 1, tuple(M(e.dets, e.obs, e.weight + r.choice([4, 8, 20])) for e in lo.mechs))
        shots = [(list(s), [0] * p) for s in sorted({s for s, _ in tp.brute(lo)}) for p in (0, 1)]
        out = tmp_path / str(t)
        q.write_inputs(out, lo, [s for s, _ in shots], [p for _, p in shots], None, hi)
        pm_duals.certify_robust(out, 500)
        code, text, err = q.check(out)
        assert code == 0, err or text
        certs = [c.splitlines()[1:] for c in (out / "cert.txt").read_text(encoding="utf-8").removesuffix("end\n").split("\nshot ")[1:]]
        inner = [q.Model(lo.m, 1, tuple(M(e.dets, e.obs, e.weight + d) for e in x.mechs)) for x, d in ((lo, slack), (hi, -slack))]
        for (s, p), v, c in zip(shots, q.verdicts(text), certs, strict=True):
            if v[0] == "refutable":
                safe = refuted_unrounded(hi, c, int(v[1]), slack)
                count[safe] += 1
                assert not safe or tp.brute_box(*inner, s, len(p)) in ("refutable", "wrong")
    print(count)
    assert min(count.values()) > 5
