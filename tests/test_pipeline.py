"""End-to-end tests: worked example, brute-force ground truth, malformed inputs (T5)."""
import ast
import random
import sys
from collections import defaultdict
from decimal import Decimal
from fractions import Fraction
from pathlib import Path

import pytest
import stim

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "python"))
import qectool as q  # noqa: E402

M = q.Mechanism
D3 = q.Model(4, 1, tuple(M(d, o, 2) for d, o in [
    ((0,), (0,)), ((0,), (0,)), ((2,), (0,)), ((0, 3), ()), ((0, 1), ()), ((1, 2), ()),
    ((3,), ()), ((1,), ()), ((1,), ())]))


def run(tmp, model, fired, preds, wit=None, *flags):
    q.write_inputs(tmp, model, fired, preds, wit)
    q.certify(tmp, *flags)
    code, out, err = q.check(tmp)
    return code, [l.split()[1:] for l in out.splitlines() if not l.startswith("#")], err


def test_worked_example(tmp_path):
    code, v, _ = run(tmp_path, D3, [[], [0, 1], [0], [0]], [[], [], [], [0]])
    assert code == 0
    assert v[0] == ["correct", "6", "0", "0", "optimal"]     # distance 3, doubled
    assert v[1] == ["correct", "4", "2", "1", "optimal"]     # {5}
    assert v[2] == ["wrong", "2", "4", "1"]                  # faulty decoder
    assert v[3] == ["correct", "4", "2", "1", "optimal"]


def random_model(r):
    """Random matchable model. Class bits come from a hidden potential, so twists are needed."""
    m, n = r.randint(1, 6), r.randint(1, 12)
    phi = [r.randint(0, 1) for _ in range(m)]
    ms = []
    for _ in range(n):
        d = tuple(sorted(r.sample(range(m), min(m, r.choice([0, 1, 1, 2, 2, 2])))))
        bit = r.randint(0, 1) if len(d) < 2 else phi[d[0]] ^ phi[d[1]]
        if d or bit:
            ms.append(M(d, (0,) if bit else (), 2 * r.randint(0, 6)))
    return q.Model(m, 1, tuple(ms))


def brute(model):
    best = defaultdict(lambda: None)
    for x in range(1 << len(model.mechs)):
        s, l, w = set(), 0, 0
        for j, e in enumerate(model.mechs):
            if x >> j & 1:
                s ^= set(e.dets); l ^= len(e.obs); w += e.weight
        key = (tuple(sorted(s)), l)
        if best[key] is None or w < best[key]:
            best[key] = w
    return best


@pytest.mark.parametrize("seed", range(60))
@pytest.mark.parametrize("flags", [(), ("--sparse",), ("--tree",)])
def test_brute_force(tmp_path, seed, flags):
    r = random.Random(seed)
    model = random_model(r)
    best = brute(model)
    synd = sorted({s for s, _ in best})
    shots = [(list(s), [0] * p) for s in synd for p in (0, 1)]
    _, v, err = run(tmp_path, model, [s for s, _ in shots], [p for _, p in shots], None, *flags)
    assert not err
    for (s, p), got in zip(shots, v, strict=True):
        mine, other = best.get((tuple(s), len(p))), best.get((tuple(s), 1 - len(p)))
        if mine is not None and (other is None or mine < other):
            assert got[0] == "correct" and int(got[2]) == mine and got[4] == "optimal"
            assert other is None or int(got[1]) == other          # tight
            assert other is not None or int(got[1]) > mine
        elif mine is None or other < mine:
            assert got[0] == "wrong" and int(got[1]) == other
            assert mine is None or int(got[2]) == mine            # tight
        else:
            assert got == ["radius", str(other)]                  # a tie is never certified


@pytest.fixture(scope="module")
def good(tmp_path_factory):
    """A real d = 3 circuit-level batch with a valid certificate."""
    out = tmp_path_factory.mktemp("good")
    c = q.memory(3, 3e-3)
    model = q.graphlike(c)
    dets, _ = q.sample(c, 40, 5)
    q.write_inputs(out, model, *q.decode(model, dets))
    q.certify(out)
    code, text, _ = q.check(out)
    assert code == 0 and "correct+optimal 40" in text
    return out


def verdicts_after(good, tmp, cert=None, shots=None, dem=None, rehash=False):
    texts = {f: (good / f).read_text(encoding="utf-8") for f in ("model.dem", "shots.txt", "cert.txt")}
    for f, g in (("cert.txt", cert), ("shots.txt", shots), ("model.dem", dem)):
        if g:
            new = g(texts[f])
            assert new != texts[f], "mutation did nothing"
            texts[f] = new
    for f, t in texts.items():
        (tmp / f).write_text(t, encoding="utf-8", newline="\n")
    if rehash:
        l = (tmp / "cert.txt").read_text(encoding="utf-8").split("\n")
        l[1], l[2] = "dem " + q.sha(tmp / "model.dem"), "shots " + q.sha(tmp / "shots.txt")
        (tmp / "cert.txt").write_text("\n".join(l), encoding="utf-8", newline="\n")
    return q.check(tmp)


def edit(key, f, nth=0):
    """Apply f to the numbers of the nth line that starts with key (and holds no chain)."""
    def g(text):
        ls = text.split("\n")
        i = [i for i, l in enumerate(ls) if l.startswith(key + " ") and l.split()[1] != "C"][nth]
        head = 2 if ls[i].split()[1] in "TP" else 1
        t = ls[i].split()
        ls[i] = " ".join(t[:head] + [str(x) for x in f(list(map(int, t[head:])))])
        return "\n".join(ls)
    return g


def bump(i, d):
    return lambda v: v[:i] + [v[i] + d] + v[i + 1:]


@pytest.mark.parametrize("name,mutate", [
    ("capacity exceeded by one, opposite", edit("o", bump(2, 1))),
    ("capacity exceeded by one, syndrome", edit("h", bump(2, 1))),
    ("huge multiplicity", edit("o", lambda v: v[:2] + [10**18 - 1] + v[3:])),
    ("number too long", edit("o", lambda v: v[:2] + [10**18] + v[3:])),
    ("wrong parity", edit("o", lambda v: v[:1] + [0, 1, 0] + v[1:] if v[0] else v)),
    ("row out of range", edit("o", bump(4, 10**6))),
    ("count too large", edit("o", bump(0, 1))),
    ("count too small", edit("o", bump(0, -1))),
    ("truncated numbers", edit("o", lambda v: v[:-1])),
    ("witness drops a mechanism", edit("w", lambda v: [v[0] - 1] + v[1:-1])),
    ("witness repeats a mechanism", edit("w", lambda v: [v[0] + 2] + v[1:] + v[-1:] * 2)),
    ("witness out of range", edit("w", lambda v: [v[0]] + v[1:-1] + [10**9])),
    ("missing end", lambda t: t[: -len("end\n")]),
    ("text after end", lambda t: t + "x\n"),
    ("double space", lambda t: t.replace("shot 3\n", "shot  3\n")),
    ("shot missing", lambda t: t.replace("shot 7\n", "")),
    ("shots renumbered", lambda t: t.replace("shot 3\n", "shot 4\n", 1)),
    ("leading zero", lambda t: t.replace("w 1 ", "w 01 ", 1)),
    ("underscore in number", lambda t: t.replace("w 1 ", "w 1_0 ", 1)),
    ("unknown part", lambda t: t.replace("\nw ", "\nz ", 1)),
    ("repeated part", lambda t: t.replace("\nh ", "\nh T 0\nh ", 1)),
    ("two packings for one observable", lambda t: t.replace("\no ", "\no T 0\no ", 1)),
    ("wrong version", lambda t: t.replace("qeccert 1", "qeccert 2", 1)),
])
def test_malformed_certificate(good, tmp_path, name, mutate):
    code, out, err = verdicts_after(good, tmp_path, cert=mutate)
    assert code in (1, 2), name
    if code == 1:
        assert "rejected 1\n" in out, name    # that shot and no other
    else:
        assert err.startswith("REJECTED")


def chain_edit(f):
    """Apply f to the links (y, rows) of the first chain in the file."""
    def g(text):
        ls = text.split("\n")
        i = next(i for i, l in enumerate(ls) if l.startswith("o C "))
        t = ls[i].split()
        cut = t.index("T") if "T" in t else len(t)
        v, links = list(map(int, t[3:cut])), []
        while v:
            links.append((v[0], v[2:2 + v[1]])); v = v[2 + v[1]:]
        links = f(links)
        body = [str(x) for y, own in links for x in (y, len(own), *own)]
        ls[i] = " ".join(["o", "C", str(len(links)), *body, *t[cut:]])
        return "\n".join(ls)
    return g


@pytest.mark.parametrize("name,f", [
    ("one unit too much", lambda c: [(c[0][0] + 1, c[0][1])] + c[1:]),
    ("one unit too much at the end", lambda c: c[:-1] + [(c[-1][0] + 1, c[-1][1])]),
    ("observable row missing", lambda c: [(y, [x for x in own if x != 24]) for y, own in c]),
    ("observable row twice", lambda c: c[:-1] + [(c[-1][0], c[-1][1] + [24])]),
    ("row out of range", lambda c: [(c[0][0], c[0][1] + [25])] + c[1:]),
    ("overflowing multiplicity", lambda c: [(10**18 - 1, c[0][1])] + c[1:]),
    ("chain repeated", lambda c: c + [(c[0][0], [])]),
])
def test_malformed_chain(good, tmp_path, name, f):
    code, out, _ = verdicts_after(good, tmp_path, cert=chain_edit(f))
    assert code == 1 and "rejected 1\n" in out, name


def test_hash_mismatch(good, tmp_path):
    flip = edit("s", bump(1, 1))
    assert verdicts_after(good, tmp_path, shots=flip)[0] == 2
    weight = edit("e", bump(0, 2))
    assert verdicts_after(good, tmp_path, dem=weight)[0] == 2


def test_corrupted_prediction(good, tmp_path):
    """Same certificate, prediction of shot 0 flipped, hashes updated: parities no longer fit."""
    def flip(t):
        l = t.split("\n")
        # "s", number of detectors, detectors, number of flipped observables, observables
        t = l[1].split()
        end = 2 + int(t[1])
        l[1] = " ".join(t[:end] + (["1", "0"] if t[end:] == ["0"] else ["0"]))
        return "\n".join(l)
    code, out, _ = verdicts_after(good, tmp_path, shots=flip, rehash=True)
    assert code == 1 and out.splitlines()[0].startswith("0 rejected") and "rejected 1\n" in out


@pytest.mark.parametrize("bad", [
    edit("s", lambda v: [2, 5, 5, 0]), edit("s", lambda v: [2, 5, 3, 0]), edit("s", lambda v: [1, 999, 0]),
    edit("s", lambda v: [1, 5, 1, 1])])
def test_malformed_shots(good, tmp_path, bad):
    assert verdicts_after(good, tmp_path, shots=bad, rehash=True)[0] == 2


@pytest.mark.parametrize("bad", [
    edit("e", lambda v: [v[0], 1, 24, 0]), edit("e", lambda v: [v[0], 2, 3, 3, 0]),
    edit("dims", bump(1, 1)), edit("dims", lambda v: v[:2] + [0])])
def test_malformed_model(good, tmp_path, bad):
    assert verdicts_after(good, tmp_path, dem=bad, rehash=True)[0] == 2


def test_inconsistent_syndrome(tmp_path):
    """Detector 1 is touched by no mechanism: nothing may be called correct or wrong."""
    model = q.Model(2, 1, (M((0,), (0,), 2), M((0,), (), 4)))
    _, v, _ = run(tmp_path, model, [[1], [0, 1]], [[], [0]])
    assert all(x[0] == "radius" for x in v)


def test_random_bit_noise(good, tmp_path):
    """Random single-character edits never raise a verdict above the optimum."""
    base = {l.split()[0]: l.split()[1:] for l in q.check(good)[1].splitlines() if l[0] != "#"}
    r = random.Random(1)
    text = (good / "cert.txt").read_text(encoding="utf-8")
    for f in ("model.dem", "shots.txt"):
        (tmp_path / f).write_text((good / f).read_text(encoding="utf-8"), encoding="utf-8", newline="\n")
    start = text.index("shot 0\n")
    seen = 0
    for _ in range(300):
        i = r.randrange(start, len(text))
        (tmp_path / "cert.txt").write_text(text[:i] + r.choice("0123456789 T\n") + text[i + 1:], encoding="utf-8", newline="\n")
        code, out, _ = q.check(tmp_path)
        seen += code != 0
        if code == 2:
            continue
        for l in out.splitlines():
            if l[0] == "#" or " rejected" in l:
                continue
            i_, *v = l.split()
            w = base[i_]
            assert v[0] in ("correct", "radius")
            assert int(v[1]) <= int(w[1])
            if v[0] == "correct":
                assert int(v[2]) >= int(w[2]) and (v[4] == "-" or v[2] == w[2])
    assert seen > 100


def exp_bounds(x: Fraction) -> tuple[Fraction, Fraction]:
    """Rational bounds on exp(x) for x >= 0 from the Taylor series of exp(x / 2^s), squared s times."""
    s = max(0, x.numerator // x.denominator + 1).bit_length() + 1
    y, t, a = x / 2**s, Fraction(1), Fraction(0)
    for k in range(1, 30):
        a += t; t = t * y / k
    lo, hi = a, a + 2 * t
    for _ in range(s):
        cut = 10**60
        lo, hi = Fraction((lo * lo * cut).__floor__(), cut), Fraction((hi * hi * cut).__ceil__(), cut)
    return lo, hi


@pytest.mark.parametrize("step", ["0.1", "0.001"])
def test_rounding_with_rational_arithmetic(step):
    """The trusted rounding against exact rational bounds: exp(w step) <= (1-p)/p <= exp((w+1) step)."""
    r = random.Random(3)
    ps = [Decimal(r.random()) / 2 for _ in range(150)] + [Decimal(10) ** -k for k in range(1, 9)]
    for p in ps:
        w = q.quantise(p, Decimal(step))
        assert w % 2 == 0
        odds = (1 - Fraction(p)) / Fraction(p)
        assert exp_bounds(w // 2 * Fraction(step))[1] <= odds <= exp_bounds((w // 2 + 1) * Fraction(step))[0]


def test_real_margin_is_sound(tmp_path):
    """Verdicts with a positive reduced margin agree with brute force on the unrounded weights."""
    r, seen = random.Random(9), 0
    for t in range(25):
        base = random_model(r)
        real = [r.uniform(0, 6) for _ in base.mechs]
        model = q.Model(base.m, 1, tuple(M(e.dets, e.obs, 2 * int(u / 0.5)) for e, u in zip(base.mechs, real)))
        best = defaultdict(lambda: float("inf"))
        for x in range(1 << len(real)):
            s, l, w = set(), 0, 0.0
            for j, e in enumerate(model.mechs):
                if x >> j & 1:
                    s ^= set(e.dets); l ^= len(e.obs); w += real[j]
            key = (tuple(sorted(s)), l)
            best[key] = min(best[key], w)
        shots = [(list(s), [0] * p) for s in sorted({s for s, _ in best}) for p in (0, 1)]
        out = tmp_path / str(t)
        _, v, _ = run(out, model, [s for s, _ in shots], [p for _, p in shots])
        for (s, p), got, margin in zip(shots, v, q.real_margin(v, "0.5"), strict=True):
            own, other = best[tuple(s), len(p)], best[tuple(s), 1 - len(p)]
            if margin > 0:
                seen += 1
                assert (other - own if got[0] == "correct" else own - other) >= margin - 1e-9
    assert seen > 100


def test_reused_directory_drops_the_old_witness(tmp_path):
    c = q.memory(3, 0.003)
    model = q.graphlike(c)
    for seed in (1, 2):
        fired, pred, wit = q.decode(model, q.sample(c, 20, seed)[0])
        q.write_inputs(tmp_path, model, fired, pred, wit if seed == 1 else None)
        q.certify(tmp_path)
        assert {v[0] for v in q.verdicts(q.check(tmp_path)[1])} == {"correct"}


def test_mechanism_with_probability_one_half(tmp_path):
    """Weight zero is exact, not rounded; verdicts still agree with brute force."""
    dem = stim.DetectorErrorModel("""
        error(0.1) D0 L0
        error(0.5) D0 D1
        error(0.2) D1 D2
        error(0.03) D2
        error(0.01) D1 L0""")
    model = q.graphlike(dem)
    assert sorted(e.weight for e in model.mechs)[0] == 0
    shots = [[i for i in range(3) if s >> i & 1] for s in range(8)]
    best = {}
    for f in range(1 << 5):
        syn, cls, w = 0, 0, 0
        for j, e in enumerate(model.mechs):
            if f >> j & 1:
                syn ^= sum(1 << d for d in e.dets); cls ^= len(e.obs); w += e.weight
        best[syn, cls] = min(best.get((syn, cls), 10**9), w)
    for pred in (0, 1):
        q.write_inputs(tmp_path, model, shots, [[0] * pred] * 8, None)
        q.certify(tmp_path)
        code, text, _ = q.check(tmp_path)
        assert code == 0
        for s, v in enumerate(q.verdicts(text)):
            own, other = best[s, pred], best[s, 1 - pred]
            assert v[0] == ("correct" if own < other else "wrong" if other < own else "radius")


def brute_box(lo, hi, syndrome, pred):
    """What holds in the whole box, by enumeration. If any model makes a fault f lightest, then the one with f at its lower and
    everything else at its upper weights does, so one corner per fault is enough."""
    faults = {0: [], 1: []}
    for x in range(1 << len(lo.mechs)):
        s, l, f = set(), 0, []
        for j, e in enumerate(lo.mechs):
            if x >> j & 1:
                s ^= set(e.dets); l ^= len(e.obs); f.append(j)
        if tuple(sorted(s)) == tuple(syndrome):
            faults[l].append(frozenset(f))

    def wins(cls, strictly):
        """Is class `cls` (strictly) lightest in some model of the box?"""
        for f in faults[cls]:
            cost = lambda g: sum(lo.mechs[j].weight if j in f else hi.mechs[j].weight for j in g)
            other = min(map(cost, faults[1 - cls]), default=float("inf"))
            if cost(f) < other or (cost(f) == other and not strictly):
                return True
        return False

    if not wins(1 - pred, False):
        return "correct"
    if not wins(pred, False):
        return "wrong"
    return "refutable" if wins(1 - pred, True) else "undecided"


def exact_gap(lo, hi, syndrome, pred):
    """Smallest gap over the box: for a fault f of the other class, the model with f at its lower and everything else at its upper weights
    minimises the difference to every fault of the predicted class at once."""
    best = None
    faults = {0: [], 1: []}
    for x in range(1 << len(lo.mechs)):
        s, l, f = set(), 0, []
        for j, e in enumerate(lo.mechs):
            if x >> j & 1:
                s ^= set(e.dets); l ^= len(e.obs); f.append(j)
        if tuple(sorted(s)) == tuple(syndrome):
            faults[l].append(set(f))
    for f in faults[1 - pred]:
        cost = lambda g: sum(lo.mechs[j].weight if j in f else hi.mechs[j].weight for j in g)
        gap = cost(f) - min(map(cost, faults[pred]))
        best = gap if best is None else min(best, gap)
    return best


def widen(r, model, most):
    ws = [e.weight for e in model.mechs]
    up = [w + 2 * r.randint(0, most) for w in ws]
    return q.Model(model.m, 1, tuple(M(e.dets, e.obs, u) for e, u in zip(model.mechs, up)))


def test_robust_verdicts_brute_force(tmp_path):
    """Every robust statement is true; the generator finds nearly all of those that are."""
    r, count, tight = random.Random(21), defaultdict(int), defaultdict(int)
    for t in range(200):
        lo = random_model(r)
        if len(lo.mechs) > 9:
            continue
        hi = widen(r, lo, r.choice([0, 1, 2, 4]))
        synd = sorted({s for s, _ in brute(lo)})
        shots = [(list(s), [0] * p) for s in synd for p in (0, 1)]
        out = tmp_path / str(t)
        q.write_inputs(out, lo, [s for s, _ in shots], [p for _, p in shots], None, hi)
        q.certify(out)
        code, text, err = q.check(out)
        assert code == 0, err or text
        for (s, p), v in zip(shots, q.verdicts(text), strict=True):
            truth = brute_box(lo, hi, s, len(p))
            count[truth, v[0]] += 1
            if v[0] == "correct" or v[0] == "wrong":
                assert v[0] == truth
            if v[0] == "refutable":
                assert truth in ("refutable", "wrong")
            if v[0] != "undecided":
                assert int(v[1]) > 0
            if v[0] == "correct":
                exact = exact_gap(lo, hi, s, len(p))
                if exact is not None:       # else there is no fault of the other class
                    assert int(v[1]) <= exact
                    tight[int(v[1]) == exact] += 1
    print(dict(count), dict(tight))
    assert tight[True] > 0.9 * sum(tight.values())
    assert count["correct", "correct"] > 500 and count["wrong", "wrong"] > 500 and count["refutable", "refutable"] > 100
    lost = sum(n for (a, b), n in count.items() if a != b)
    assert lost < 0.05 * sum(count.values())


def test_robust_verdicts_of_a_single_model(good, tmp_path):
    """With equal lower and upper weights the robust verdict is the ordinary one."""
    c = q.memory(3, 3e-3)
    model = q.graphlike(c)
    fired, pred, _ = q.decode(model, q.sample(c, 40, 5)[0])
    q.write_inputs(tmp_path, model, fired, pred, None, model)
    q.certify(tmp_path)
    code, text, _ = q.check(tmp_path)
    plain = q.verdicts(q.check(good)[1])
    assert code == 0
    assert [v[1] for v in q.verdicts(text)] == [str(int(v[1]) - int(v[2])) for v in plain]


@pytest.mark.parametrize("damage", ["weight below", "other mechanism", "hash", "load"])
def test_robust_inputs_are_checked(tmp_path, damage):
    c = q.memory(3, 3e-3)
    lo = q.graphlike(c)
    hi = widen(random.Random(1), lo, 3)
    fired, pred, _ = q.decode(lo, q.sample(c, 20, 5)[0])
    q.write_inputs(tmp_path, lo, fired, pred, None, hi)
    q.certify(tmp_path)
    up, cert = tmp_path / "upper.dem", tmp_path / "cert.txt"
    old = q.sha(up)
    if damage == "load":        # an overloaded item in the first packing that has one
        lines = cert.read_text(encoding="utf-8").split("\n")
        i = next(i for i, l in enumerate(lines) if l.startswith(("o T", "o C")))
        f = lines[i].split()
        k = 4 if f[1] == "T" else 3
        f[k] = str(int(f[k]) + 10**6)
        lines[i] = " ".join(f)
        cert.write_text("\n".join(lines), encoding="utf-8", newline="\n")
        code, text, _ = q.check(tmp_path)
        assert code == 1 and "rejected 1" in text
        return
    m = list(hi.mechs)
    if damage == "weight below":
        m[3] = M(m[3].dets, m[3].obs, lo.mechs[3].weight - 2)
    if damage == "other mechanism":
        m[3] = M(m[3].dets, () if m[3].obs else (0,), m[3].weight)
    if damage == "hash":
        m[3] = M(m[3].dets, m[3].obs, m[3].weight + 2)
    up.write_text(q.Model(hi.m, 1, tuple(m)).text(), encoding="utf-8", newline="\n")
    if damage != "hash":
        cert.write_text(cert.read_text(encoding="utf-8").replace(old, q.sha(up)), encoding="utf-8", newline="\n")
    code, _, err = q.check(tmp_path)
    assert code == 2 and "upper" in err


def test_box_contains_the_scaled_models():
    """Every model, multiplied by its factor, lies between the two weight vectors."""
    c = [q.memory(3, p).detector_error_model(decompose_errors=True) for p in (0.003, 0.004)]
    lo, hi, scale = q.box(c, "0.001")
    assert scale[0] == 1 and scale[1] > 1
    for s, f in zip(c, scale):
        for p, a, b in zip(q.probabilities(s)[2].values(), lo.mechs, hi.mechs, strict=True):
            w = f * float(((1 - p) / p).ln()) / 0.0005
            assert a.weight <= w + 1e-6 and w <= b.weight + 1e-6
    assert q.box(c, "0.001", rescale=False)[2] == [1, 1]


def test_line_ends(good, tmp_path):
    """CRLF files are refused with a message that says so, and no script writes them on any system."""
    for f in ("model.dem", "shots.txt", "cert.txt"):
        (tmp_path / f).write_bytes((good / f).read_bytes())
    (tmp_path / "model.dem").write_bytes((good / "model.dem").read_bytes().replace(b"\n", b"\r\n"))
    l = (good / "cert.txt").read_bytes().split(b"\n")
    l[1] = b"dem " + q.sha(tmp_path / "model.dem").encode()
    (tmp_path / "cert.txt").write_bytes(b"\n".join(l))
    code, _, err = q.check(tmp_path)
    assert code == 2 and "CRLF" in err
    root = Path(__file__).resolve().parent.parent
    for f in root.glob("*/*.py"):
        for x in ast.walk(ast.parse(f.read_text(encoding="utf-8"))):
            if isinstance(x, ast.Call) and isinstance(x.func, ast.Attribute) and x.func.attr == "write_text":
                assert any(k.arg == "newline" for k in x.keywords), f"{f}:{x.lineno}"
