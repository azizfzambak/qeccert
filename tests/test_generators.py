"""Generators for hyperedge models, several observables and PyMatching's own duals, against enumeration."""
import random
import subprocess
import sys
from collections import Counter, defaultdict
from pathlib import Path

import numpy as np
import pytest

sys.path[:0] = [str(Path(__file__).resolve().parent.parent / "python"), str(Path(__file__).resolve().parent)]
import qectool as q  # noqa: E402
from test_pipeline import M, brute, brute_box, random_model, widen

M = q.Mechanism


def hyper_model(r, k):
    m, n = r.randint(2, 6), r.randint(3, 11)
    ms = {(tuple(sorted(r.sample(range(m), r.randint(1, min(m, 5))))), tuple(i for i in range(k) if r.random() < 0.3)) for _ in range(n)}
    return q.Model(m, k, tuple(M(d, o, 2000 * r.randint(1, 9)) for d, o in sorted(ms)))


def enumerate_classes(model):
    """syndrome -> class -> least weight."""
    best = defaultdict(dict)
    for x in range(1 << len(model.mechs)):
        s, l, w = set(), set(), 0
        for j, e in enumerate(model.mechs):
            if x >> j & 1:
                s ^= set(e.dets); l ^= set(e.obs); w += e.weight
        s, l = tuple(sorted(s)), tuple(sorted(l))
        best[s][l] = min(best[s].get(l, w), w)
    return best


@pytest.mark.parametrize("k", [1, 2, 3])
def test_linear_programming(k):
    """The checker's statements are true, the faults are lightest, and nearly every decision is proven."""
    hyper, audit = pytest.importorskip("hyper"), pytest.importorskip("hyper_audit")
    r, total, proven = random.Random(k), 0, 0
    for _ in range(25):
        model = hyper_model(r, k)
        A, w = hyper.matrix(model)
        m, truth = model.m, enumerate_classes(model)
        fired, preds, certs = [], [], []
        for s, cls in truth.items():
            b = np.zeros(m, dtype=np.uint8); b[list(s)] = 1
            syn, value, e, weight, load = hyper.solve(A[:m], w, b)
            assert weight == min(cls.values()) and value <= weight and (load <= w).all()
            c = tuple(np.flatnonzero(A[m:].astype(int) @ e % 2).tolist())
            lines = ["w " + hyper.fault_text(e), "h " + hyper.packing_text(syn)]
            possible = True
            for i in range(k):
                sub = [*range(m), m + i]
                rhs = np.r_[b, i not in c].astype(np.uint8)
                if hyper.rank2(np.c_[A[sub], rhs]) > hyper.rank2(A[sub]):
                    possible = False        # no fault of this kind exists; the generator has nothing to offer here
                    break
                items, v, *_ = hyper.solve(A[sub], w, rhs, fault=False)
                assert v <= min((x for l, x in cls.items() if (i in l) != (i in c)))
                lines.append("o " + hyper.packing_text([(y, [m + i if u == m else u for u in us]) for y, us in items]))
            if possible:
                fired.append(list(s)); preds.append(list(c)); certs.append(lines)
        v, _ = audit.run_checker(model, fired, preds, certs)
        for s, p, x in zip(fired, preds, v, strict=True):
            cls = truth[tuple(s)]
            own, other = cls[tuple(p)], min(y for l, y in cls.items() if l != tuple(p))
            total += own < other
            proven += x[0] == "correct"
            if x[0] == "correct":
                assert int(x[1]) <= other and int(x[2]) == own < other
            else:
                assert x[0] == "radius" and int(x[1]) <= other
    assert total > 100 and proven > 0.95 * total


def test_duals_of_pymatching(tmp_path):
    """Packings read off PyMatching's final state are valid and exactly as strong as the lightest fault."""
    pm = pytest.importorskip("pm_duals")
    if not pm.TOOL.exists():
        pytest.skip("certifier/pm_duals is not built")
    r, seen = random.Random(4), 0
    for t in range(60):
        base = random_model(r)
        have = {(e.dets, e.obs) for e in base.mechs}
        ms = [M(e.dets, e.obs, 2 * r.randint(1, 60)) for e in base.mechs if e.dets]
        # a boundary mechanism of either class at one detector per component keeps both classes possible
        ms += [M((d,), o, 2 * r.randint(1, 60)) for d in range(base.m) for o in ((), (0,)) if ((d,), o) not in have and (r.random() < 0.3 or d == 0)]
        model = q.Model(base.m, 1, tuple(ms))
        if len(ms) > 14:
            continue
        best = brute(model)
        synd = [s for s in sorted({s for s, _ in best}) if best[s, 0] is not None and best[s, 1] is not None]
        dets = np.zeros((len(synd), model.m), dtype=np.uint8)
        for i, s in enumerate(synd):
            dets[i, list(s)] = 1
        try:
            pred, W, faults = pm.classes(model, dets)
        except ValueError:
            continue        # a component without boundary
        assert [tuple(x) for x in W.tolist()] == [(best[s, 0], best[s, 1]) for s in synd]
        out = tmp_path / str(t)
        q.write_inputs(out, model, [list(s) for s in synd], [[0] * int(p) for p in pred], faults)
        pm.certify(out, 1 - pred)
        code, text, err = q.check(out)
        assert code == 0, err or text
        for (own, other), p, v in zip(W, pred, q.verdicts(text), strict=True):
            own, other = (own, other) if p == 0 else (other, own)
            assert int(v[1]) == other and v[0] == ("correct" if own < other else "radius")
            seen += 1
    assert seen > 200


def test_calibration_model():
    """The noisy circuit made from a transpiled repetition-code circuit has deterministic detectors and distance d."""
    ibm = pytest.importorskip("ibm_repetition")
    d, rounds, chain = 3, 2, "0_1_2_3_4"
    lines = ["OPENQASM 3.0;", 'include "stdgates.inc";', f"bit[3] c_data_{chain};", f"bit[4] c_syndrome_{chain};"]
    h = lambda x: [f"rz(pi/2) ${x};", f"sx ${x};", f"rz(pi/2) ${x};"]
    for t in range(rounds):
        for a in (1, 3):
            lines += h(a) + [f"cz ${a - 1}, ${a};", f"cz ${a + 1}, ${a};"] + h(a)
        for i, a in enumerate((1, 3)):
            lines.append(f"c_syndrome_{chain}[{2 * t + i}] = measure ${a};")
        if t + 1 < rounds:
            lines += ["reset $1;", "reset $3;"]
    lines += [f"c_data_{chain}[{i}] = measure ${x};" for i, x in enumerate((0, 2, 4))]
    ops = ibm.chain_ops("\n".join(lines), chain)
    err = {("sx", x): 3e-4 for x in range(5)} | {("cz", a, b): 2e-3 for a, b in ((0, 1), (2, 1), (2, 3), (4, 3))}
    length = {(g, x): 1500 for g in ("measure", "reset") for x in range(5)}
    cal = dict(err=err, length=length, usual=1500, qubits=[dict(T1=200.0, T2=100.0, readout_error=0.01)] * 5)
    c, record = ibm.noisy(ops, cal, d, rounds)
    dem = c.detector_error_model(decompose_errors=True)     # raises if a detector is not deterministic
    assert dem.num_detectors == 6 and len(record) == 7
    assert len(c.shortest_graphlike_error()) == 3
    del err["cz", 2, 3]
    with pytest.raises(ValueError):
        ibm.noisy(ops, cal, d, rounds)


def test_robust_verdicts_with_duals():
    """Robust certificates made with PyMatching give true statements and miss few."""
    pm, rob = pytest.importorskip("pm_duals"), pytest.importorskip("robust")
    if not pm.TOOL.exists():
        pytest.skip("certifier/pm_duals is not built")
    r, count = random.Random(8), Counter()
    for _ in range(120):
        base = random_model(r)
        have = {(e.dets, e.obs) for e in base.mechs}
        ms = [M(e.dets, e.obs, 2 * r.randint(1, 20)) for e in base.mechs if e.dets]
        ms += [M((0,), o, 2 * r.randint(1, 20)) for o in ((), (0,)) if ((0,), o) not in have]
        lo = q.Model(base.m, 1, tuple(ms))
        if len(ms) > 9:
            continue
        hi = widen(r, lo, r.choice([0, 1, 2, 4]))
        best = brute(lo)
        synd = [s for s in sorted({s for s, _ in best}) if best[s, 0] is not None and best[s, 1] is not None]
        dets = np.zeros((2 * len(synd), lo.m), dtype=np.uint8)
        for i, s in enumerate(synd):
            dets[2 * i:2 * i + 2, list(s)] = 1
        pred = np.arange(len(dets)) % 2
        try:
            pm.both(lo, dets[:1])
        except ValueError:
            continue        # a component without boundary
        kind = rob.verdicts(lo, hi, dets, pred, pm.certify_robust, slack=0)[0]
        # the same box as if rounded outward from the box one unit further in (never below its midpoint)
        a = [min(x.weight + 1, (x.weight + y.weight) // 2) for x, y in zip(lo.mechs, hi.mechs)]
        b = [max(y.weight - 1, (x.weight + y.weight) // 2) for x, y in zip(lo.mechs, hi.mechs)]
        inner = [q.Model(lo.m, 1, tuple(M(e.dets, e.obs, w) for e, w in zip(ms, ws))) for ws in (a, b)]
        safe = rob.verdicts(lo, hi, dets, pred, pm.certify_robust, slack=1)[0]
        for i, p in enumerate(pred):
            truth = brute_box(lo, hi, synd[i // 2], int(p))
            assert safe[i] == kind[i] or (kind[i], safe[i]) == ("refutable", "undecided")
            if safe[i] == "refutable":
                assert brute_box(*inner, synd[i // 2], int(p)) in ("refutable", "wrong")
                count["safe"] += 1
            count[truth, kind[i]] += 1
            assert kind[i] == truth or kind[i] == "undecided" or (kind[i], truth) == ("refutable", "wrong")
    assert count["correct", "correct"] > 200 and count["wrong", "wrong"] > 200 and count["refutable", "refutable"] > 40
    assert count.pop("safe") > 5
    assert sum(n for (a, b), n in count.items() if a != b) < 0.05 * sum(count.values())


def explicit(model):
    """All faults of a small model by syndrome and class."""
    res = {}
    for x in range(1 << len(model.mechs)):
        s, l, f = 0, 0, []
        for j, e in enumerate(model.mechs):
            if x >> j & 1:
                s ^= sum(1 << d for d in e.dets); l ^= len(e.obs); f.append(j)
        res.setdefault((s, l), []).append(f)
    return res


def test_path_verdicts(tmp_path):
    """Verdicts along the path between two small models against exact arithmetic on the lower envelopes of both classes."""
    pm, path = pytest.importorskip("pm_duals"), pytest.importorskip("path")
    if not pm.TOOL.exists():
        pytest.skip("certifier/pm_duals is not built")
    r, count = random.Random(3), Counter()
    for t in range(60):
        base = random_model(r)
        have = {(e.dets, e.obs) for e in base.mechs}
        shape = [(e.dets, e.obs) for e in base.mechs if e.dets] + [((0,), o) for o in ((), (0,)) if ((0,), o) not in have]
        if len(shape) > 9:
            continue
        A, B = (q.Model(base.m, 1, tuple(M(*x, 2 * r.randint(1, 30)) for x in shape)) for _ in range(2))
        faults = explicit(A)
        synd = [s for s in range(1 << A.m) if (s, 0) in faults and (s, 1) in faults]
        dets = np.array([[s >> d & 1 for d in range(A.m)] for s in synd for _ in range(2)], dtype=np.uint8)
        pred = np.arange(len(dets)) % 2
        try:
            pm.both(A, dets[:1])
        except ValueError:
            continue        # a component without boundary
        e = t % 3
        res, parts, *_ = path.verdicts(A, B, dets, pred, e)
        wa, wb = (np.array([x.weight for x in m.mechs]) for m in (A, B))
        for s, c, v, n in zip(np.repeat(synd, 2), pred, res, parts):
            own, other = ([(int(wa[f].sum()), int(wb[f].sum())) for f in faults[s, k]] for k in (c, 1 - c))
            best = lambda ls, a, b: min(a * x + b * y for x, y in ls)
            if v[0] == "refutable":
                a, b = int(v[1]), int(v[2])
                assert best(other, a, b) < best(own, a, b)
            # The sign can only change where a line of one class crosses one of the other.
            cuts = [(abs(y - z), abs(x - w)) for x, y in own for w, z in other if (x - w) * (y - z) < 0]
            at = [best(other, a, b) - best(own, a, b) for a, b in [(1, 0), (0, 1), *cuts]]
            truth = "constant" if min(at) > 0 else "refutable" if min(at) < 0 else "tie"
            if v[0] == "constant":
                assert truth == "constant"
            if e == 0:
                count[truth, v[0]] += 1
                count["several faults"] += v[0] == "constant" and n > 1
    print(count)
    assert count["constant", "constant"] > 50 and count["refutable", "refutable"] > 50 and count["several faults"] > 0
    assert count["constant", "undecided"] + count["refutable", "undecided"] <= 0.05 * sum(n for k, n in count.items() if k != "several faults")


@pytest.mark.parametrize("damage", ["none", "fault", "load", "model", "no model", "rounding", "tree", "other"])
def test_damaged_path_certificates(tmp_path, damage):
    """A certificate with a split; every damage is noticed."""
    pm = pytest.importorskip("pm_duals")
    if not pm.TOOL.exists():
        pytest.skip("certifier/pm_duals is not built")
    # Two disjoint own faults of weights (1, 9) and (9, 1) against one other-class fault of weight (7, 7): no single own fault wins at both ends.
    model = lambda *w: q.Model(2, 1, tuple(M(d, o, 20 * x) for (d, o), x in zip([((0,), ()), ((0, 1), ()), ((1,), ()), ((0,), (0,))], w)))
    A, B = model(1, 8, 1, 7), model(9, 1, 0, 7)
    (tmp_path / "model.dem").write_text(A.text(), encoding="utf-8", newline="\n"); (tmp_path / "other.dem").write_text(B.text(), encoding="utf-8", newline="\n")
    (tmp_path / "shots.txt").write_text(q.shots_text([[0]], [[]]), encoding="utf-8", newline="\n")
    subprocess.run([pm.TOOL, "path", *(tmp_path / f for f in ("model.dem", "shots.txt", "other.dem", "body.txt")), "2"], check=True)
    body = (tmp_path / "body.txt").read_text(encoding="utf-8").splitlines()
    assert body[-1] == "s" and sum(l.startswith("w ") for l in body) == 2
    e = 2
    if damage == "fault":
        i = [i for i, l in enumerate(body) if l.startswith("w ")]
        body[i[0]], body[i[1]] = body[i[1]], body[i[0]]
    if damage == "load":
        i = next(i for i, l in enumerate(body) if l.startswith("r T"))
        f = body[i].split(); f[4] = str(int(f[4]) + 1000); body[i] = " ".join(f)
    if damage == "model":
        body = [body[0], "at 1 1", "c 1 3", *(["a" + body[-2][1:]])]
    if damage == "no model":
        body = [body[0], "at 0 0", "c 1 3", "a T 0"]
    if damage == "rounding":
        e = 200
    if damage == "tree":
        body = body[:-1]
    head = ["qeccert 1", f"dem {q.sha(tmp_path / 'model.dem')}", f"shots {q.sha(tmp_path / 'shots.txt')}", f"path {e} {q.sha(tmp_path / 'other.dem')}"]
    (tmp_path / "cert.txt").write_text("\n".join([*head, *body, "end", ""]), encoding="utf-8", newline="\n")
    if damage == "other":
        (tmp_path / "other.dem").write_text(model(9, 1, 1, 7).text(), encoding="utf-8", newline="\n")
    res = subprocess.run([q.CHECK, *(tmp_path / f for f in ("model.dem", "shots.txt", "cert.txt", "other.dem")), f"--path={e}"], capture_output=True, text=True)
    assert res.returncode == {"none": 0, "other": 2}.get(damage, 1), res.stdout + res.stderr
    if damage == "none":
        assert res.stdout.startswith("0 constant")


def test_damaged_ranges(tmp_path):
    """A short run of fuzz_ranges.py; it stops at the first false verdict."""
    pm, fuzz = pytest.importorskip("pm_duals"), pytest.importorskip("fuzz_ranges")
    if not pm.TOOL.exists():
        pytest.skip("certifier/pm_duals is not built")
    fuzz.main(tmp_path / "out.json", 200, 11)
