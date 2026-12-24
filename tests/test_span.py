"""Certificates and refutations for sets of models given by points and directions, against brute force on small models."""
import random
import sys
from pathlib import Path

import numpy as np
import pytest
from scipy.optimize import linprog

sys.path[:0] = [str(Path(__file__).resolve().parent.parent / "python"), str(Path(__file__).resolve().parent)]
import pm_duals  # noqa: E402
import qectool as q  # noqa: E402

from test_branch import two_boundaries  # noqa: E402

pytestmark = pytest.mark.skipif(not pm_duals.TOOL.exists(), reason="certifier/pm_duals is built separately, see scripts/build_pm_duals.sh")


def faults(model):
    """All faults as a 0/1 matrix, grouped by (syndrome, flip)."""
    groups = {}
    for x in range(1 << len(model.mechs)):
        f = [x >> j & 1 for j in range(len(model.mechs))]
        s, l = set(), 0
        for on, e in zip(f, model.mechs):
            if on:
                s ^= set(e.dets); l ^= len(e.obs)
        groups.setdefault((tuple(sorted(s)), l), []).append(f)
    return {k: np.array(v) for k, v in groups.items()}


def truth(inside, outside, gens, point):
    """`holds`, `fails` if some fault outside is strictly lighter than all inside at a model of the set, else `tie`."""
    G, point = np.array(gens), np.array(point, dtype=int)
    tie = False
    for f in outside:
        d = (inside - f) @ G.T        # one row per fault inside: how much heavier it is, for each generator
        if ((d <= -point).all(axis=1)).any():
            continue                    # one fault inside is lighter at every point and not heavier in any direction
        K = len(gens)
        # the largest v with some mix of the generators at which every inside fault is heavier by v
        r = linprog([0] * K + [-1], np.c_[-d, np.ones(len(d))], np.zeros(len(d)), [[1] * K + [0]], [1], bounds=[(0, 1)] * K + [(None, None)])
        if -r.fun > 1e-7:
            return "fails"
        # otherwise: does it draw level with a positive share of a point?
        r = linprog(np.r_[-1.0 * point], -d, np.zeros(len(d)), [[1] * K], [1], bounds=[(0, 1)] * K)
        tie |= r.status == 0 and -r.fun > 1e-7
    return "tie" if tie else "holds"


def case(r):
    base = two_boundaries(r)
    n = len(base.mechs)
    K = r.randint(1, 4)
    point = [True] + [r.random() < 0.6 for _ in range(K - 1)]
    w = lambda p: [2 * r.choice([0, 1, 2, 5, 9]) for _ in range(n)] if p else [2 * r.choice([0, 0, 1, 3]) for _ in range(n)]
    near = [e.weight for e in base.mechs]
    gens = [near] + [[max(0, a + 2 * r.randint(-3, 3)) for a in near] if p and r.random() < 0.7 else w(p) for p in point[1:]]
    build = lambda g: q.Model(base.m, 1, tuple(q.Mechanism(e.dets, e.obs, x) for e, x in zip(base.mechs, g)))
    return base, [build(g) for g in gens], gens, point


def write(out, base, models, point, shots, nodes=300):
    q.write_inputs(out, base, [s for s, _ in shots], [p for _, p in shots], None)
    for i, m in enumerate(models):
        (out / f"g{i}.dem").write_text(m.text(), encoding="utf-8", newline="\n")
    return pm_duals.certify_span(out, [(f"g{i}.dem", p) for i, p in enumerate(point)], nodes)


def test_generator_against_brute_force(tmp_path):
    r = random.Random(21)
    count, mixes, trees = {}, 0, 0
    for t in range(150):
        base, models, gens, point = case(r)
        groups = faults(base)
        shots = [(list(s), [0] * p) for s in sorted({s for s, _ in groups}) for p in (0, 1)]
        out = tmp_path / str(t)
        flags = write(out, base, models, point, shots)
        code, text, err = q.check(out, *flags)
        assert code == 0, err or text
        body = (out / "cert.txt").read_text(encoding="utf-8")
        mixes += sum(l.startswith("m ") and not l.startswith("m 1 ") for l in body.splitlines())
        trees += sum("\nb " in x for x in body.split("\nshot "))
        for (s, p), v in zip(shots, q.verdicts(text), strict=True):
            real = truth(groups[tuple(s), len(p)], groups[tuple(s), 1 - len(p)], gens, point)
            count[real, v[0]] = count.get((real, v[0]), 0) + 1
            if v[0] == "fails":
                assert len(v) == 1 + len(gens)
    print(count, "mixes", mixes, "trees", trees)
    for (real, v), _ in count.items():
        assert v == "undecided" or v == real
    assert count.get(("holds", "undecided"), 0) + count.get(("fails", "undecided"), 0) == 0
    assert mixes > 5 and trees > 5


def test_tampering(tmp_path):
    """A certificate for one shot, set of models or point shown for another is refused, or happens to be valid there."""
    r = random.Random(22)
    refused = 0
    for t in range(60):
        base, models, gens, point = case(r)
        groups = faults(base)
        shots = [(list(s), [0] * p) for s in sorted({s for s, _ in groups}) for p in (0, 1)]
        out = tmp_path / str(t)
        flags = write(out, base, models, point, shots)
        lines = (out / "cert.txt").read_text(encoding="utf-8")
        head, *parts = lines.removesuffix("end\n").split("shot ")
        bodies = [p.split("\n", 1)[1] for p in parts]
        r.shuffle(bodies)
        (out / "cert.txt").write_text(head + "".join(f"shot {i}\n{b}" for i, b in enumerate(bodies)) + "end\n", encoding="utf-8", newline="\n")
        code, text, err = q.check(out, *flags)
        assert code in (0, 1), err
        for (s, p), v in zip(shots, q.verdicts(text), strict=True):
            if v[0] in ("holds", "fails"):
                assert v[0] == truth(groups[tuple(s), len(p)], groups[tuple(s), 1 - len(p)], gens, point)
            refused += v[0] == "rejected"
        if len(models) > 1:         # other order, one model less, a point passed off as a direction
            assert q.check(out, *flags[::-1])[0] == 2 or models[0] == models[-1]
            assert q.check(out, *flags[:-1])[0] == 2
            assert q.check(out, *flags[:-1], flags[-1].replace("--point", "--x").replace("--direction", "--point").replace("--x", "--direction"))[0] == 2
    assert refused > 100


def test_verdicts_that_survive_rounding(tmp_path):
    """If `unrounded` says yes, the verdict stays right when every stored weight grows by up to the slack."""
    from span import unrounded
    r = random.Random(22)
    count, slack = {}, 2
    for t in range(60):
        base, models, gens, _ = case(r)
        gens = [[6 * x for x in g] for g in gens]
        models = [q.Model(base.m, 1, tuple(q.Mechanism(e.dets, e.obs, x) for e, x in zip(base.mechs, g))) for g in gens]
        point = [True] * len(gens)
        groups = faults(base)
        shots = [(list(s), [0] * p) for s in sorted({s for s, _ in groups}) for p in (0, 1)]
        out = tmp_path / str(t)
        code, text, err = q.check(out, *write(out, models[0], models, point, shots))
        assert code == 0, err or text
        certs = [c.splitlines()[1:] for c in (out / "cert.txt").read_text(encoding="utf-8").removesuffix("end\n").split("\nshot ")[1:]]
        for (s, p), v, c in zip(shots, q.verdicts(text), certs, strict=True):
            if v[0] not in ("holds", "fails"):
                continue
            safe = unrounded(models, c, v[0], slack)
            count[v[0], safe] = count.get((v[0], safe), 0) + 1
            for _ in range(3 if safe else 0):
                moved = [[x + r.choice([0, slack]) for x in g] for g in gens]
                assert truth(groups[tuple(s), len(p)], groups[tuple(s), 1 - len(p)], moved, point) == v[0]
    print(count)
    assert len(count) == 4 and min(count.values()) > 5
