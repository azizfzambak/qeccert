import itertools
import os
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

import numpy as np
import pytest
import stim

import qecref
from qecref import Certificates, ErrorModel, FastDecoder, Reference, compare, wrong_shots

HARD = [[4, 1, 2, 1e-1, 0]]            # so few states and parities that much is lost and the bounds matter
PLANS = [HARD, [[6, 2, 8, 1e-3, 1]], "thorough"]


def exact(dem, observable=0):
    """Class weights for every syndrome, as fractions, straight from the definition: all sets of mechanisms."""
    mechanisms = [(sum(1 << t.val for t in e.targets_copy() if t.is_relative_detector_id()),
                   sum(t.is_logical_observable_id() and t.val == observable for t in e.targets_copy()) % 2, Fraction(e.args_copy()[0]))
                  for e in dem.flattened() if e.type == "error"]
    weights = {(0, 0): Fraction(1)}
    for flips, logical, p in mechanisms:
        new = {}
        for (s, l), w in weights.items():
            for key, x in (((s, l), w * (1 - p)), ((s ^ flips, l ^ logical), w * p)):
                new[key] = new.get(key, 0) + x
        weights = new
    return weights


def random_model(gen, detectors, mechanisms, observables=1):
    lines = []
    for _ in range(mechanisms):
        at = gen.choice(detectors, gen.integers(1, 5), replace=False)
        logical = "".join(f" L{k}" for k in range(observables) if gen.random() < .4)
        lines.append(f"error({gen.choice([.001, .01, .05, .2, .45])}) " + " ".join(f"D{v}" for v in at) + logical)
    lines.append(f"error(0.01) D0 L{observables - 1}")
    return stim.DetectorErrorModel("\n".join([*lines, f"detector D{detectors - 1}"]))


def check(c, i, w0, w1):
    """The enclosures contain the exact values, and a certified decision is the exact one."""
    if w0 + w1 == 0:
        assert c.status[i] != "certified"
        return
    p1 = w1 / (w0 + w1)
    assert Fraction(c.p1_low[i]) <= p1 <= Fraction(c.p1_high[i])
    # the masses are relative to "no mechanism occurred"
    for kept, charge, w in ((c.mass_0[i], c.charge_0[i], w0), (c.mass_1[i], c.charge_1[i], w1)):
        assert Fraction(kept) * Fraction(1 - 1e-9) <= w <= (Fraction(kept) + Fraction(charge)) * Fraction(1 + 1e-9)
    if c.status[i] == "certified":
        assert (w1 > w0) == bool(c.decision[i]) and w0 != w1


@pytest.mark.parametrize("plan", range(len(PLANS)))
def test_random_models_against_all_fault_sets(plan):
    gen = np.random.default_rng(plan)
    events = np.array(list(itertools.product((0, 1), repeat=6)), np.uint8)
    lost = 0
    for _ in range(15):
        dem = random_model(gen, 6, 14)
        # weights are relative to "no mechanism occurred", after merging
        reference = Reference(dem)
        none = Fraction(1)
        for p in reference.model.probability:
            none *= 1 - Fraction(p)
        weights = exact(dem)
        c = reference.certify(events, effort=PLANS[plan] if isinstance(PLANS[plan], str) else np.array(PLANS[plan]))
        for i, row in enumerate(events):
            s = sum(int(b) << v for v, b in enumerate(row))
            check(c, i, weights.get((s, 0), 0) / none, weights.get((s, 1), 0) / none)
        lost += (c.charge_0 + c.charge_1 > 0).sum()
        assert ((c.status == "impossible") == [all((sum(int(b) << v for v, b in enumerate(r)), l) not in weights for l in (0, 1)) for r in events]).all()
    if plan == 0:
        assert lost > 100              # otherwise nothing was tested


def surface(d=3, rounds=3, p=.01, basis="z"):
    return stim.Circuit.generated(f"surface_code:rotated_memory_{basis}", distance=d, rounds=rounds, after_clifford_depolarization=p,
                                  before_measure_flip_probability=p, after_reset_flip_probability=p)


def full_recursion(model, fired):
    """Class weights without any pruning, in plain floating point."""
    last = {}
    rows = sorted((tuple(sorted(model.detectors[a:b])), l, p / (1 - p)) for a, b, l, p in zip(model.begin, model.begin[1:], model.logical, model.probability))
    for i, (at, _, _) in enumerate(rows):
        for v in at:
            last[v] = i
    states = {(0, 0): 1.0}
    for i, (at, l, odds) in enumerate(rows):
        flips = sum(1 << int(v) for v in at)
        new = dict(states)
        for (s, k), w in states.items():
            key = s ^ flips, k ^ int(l)
            new[key] = new.get(key, 0.0) + w * odds
        for v in at:
            if last[v] == i:
                new = {(s & ~(1 << int(v)), k): w for (s, k), w in new.items() if (s >> int(v) & 1) == fired[v]}
        states = new
    return states.get((0, 0), 0.0), states.get((0, 1), 0.0)


@pytest.mark.parametrize("effort", [np.array(HARD), np.array([[8, 1, 30, 1e-3, 1]]), "quick"], ids=["hard", "coarse", "quick"])
def test_surface_code_against_the_full_recursion(effort):
    circuit = surface(rounds=2)
    model = ErrorModel(circuit.detector_error_model())
    events = circuit.compile_detector_sampler(seed=5).sample(40)
    c = Reference(model).certify(events, effort=effort)
    fired = model.arrange(events)
    for i in range(len(events)):
        w = full_recursion(model, fired[i])
        for kept, charge, x in ((c.mass_0[i], c.charge_0[i], w[0]), (c.mass_1[i], c.charge_1[i], w[1])):
            assert kept * (1 - 1e-8) <= x <= (kept + charge) * (1 + 1e-8)
        if c.certified[i]:
            assert c.decision[i] == (w[1] > w[0])
    if isinstance(effort, str):
        assert c.certified.all()


def test_order_of_detectors_does_not_matter():
    circuit = surface()
    dem = circuit.detector_error_model()
    events = circuit.compile_detector_sampler(seed=1).sample(50)
    n = dem.num_detectors
    new = np.random.default_rng(0).permutation(n)
    text = "\n".join(" ".join(f"D{new[int(t[1:])]}" if t[0] == "D" else t for t in line.split(" ")) for line in str(dem.flattened()).splitlines())
    shuffled = ErrorModel(stim.DetectorErrorModel(text))
    plain = ErrorModel(dem)
    assert shuffled.open_detectors < 1.5 * plain.open_detectors
    moved = np.zeros_like(events)
    moved[:, new] = events
    a, b = Reference(plain).certify(events), Reference(shuffled).certify(moved)
    assert a.certified.all() and b.certified.all() and (a.decision == b.decision).all()
    assert (a.p1_low <= b.p1_high).all() and (b.p1_low <= a.p1_high).all()


def test_several_observables():
    dem = random_model(np.random.default_rng(3), 5, 12, observables=2)
    with pytest.raises(ValueError, match="choose one"):
        ErrorModel(dem)
    events = np.array(list(itertools.product((0, 1), repeat=5)), np.uint8)
    for k in (0, 1):
        c, weights = Reference(dem, k).certify(events), exact(dem, k)
        for i, row in enumerate(events):
            s = sum(int(b) << v for v, b in enumerate(row))
            w = [weights.get((s, l), Fraction(0)) for l in (0, 1)]
            if sum(w):
                assert Fraction(c.p1_low[i]) <= w[1] / sum(w) <= Fraction(c.p1_high[i])


@pytest.mark.parametrize("n", [60, 95, 104, 107, 110, 400])
def test_weights_too_small_for_the_number_format(n):
    """One factor of about 1e-3 per detector: from n = 104 on the class weights are below the normal numbers and lose digits."""
    dem = stim.DetectorErrorModel("\n".join(f"error(0.001) D{v}\nerror(0.0001) D{v} L0" for v in range(n)))
    c = Reference(dem).certify(np.ones((1, n), np.uint8), effort="quick")
    a, b = (Fraction(p) / (1 - Fraction(p)) for p in (.001, .0001))
    p1 = (1 - ((a - b) / (a + b)) ** n) / 2
    assert Fraction(c.p1_low[0]) <= p1 <= Fraction(c.p1_high[0])
    assert (c.status[0] == "certified") == (n == 60) and (c.p1_low[0] == 0) == (n > 60)


def test_a_tie_is_never_certified():
    c = Reference(stim.DetectorErrorModel("error(0.1) D0\nerror(0.1) D0 L0")).certify([[1], [0]])
    assert list(c.status) == ["open", "certified"] and c.p1_low[0] < .5 < c.p1_high[0]


@pytest.mark.parametrize("text, message", [("error(0.1) D0", "no logical observable"), ("error(0.1) L0\nerror(0.1) D0", "without any detector"),
                                           ("error(1) D0 L0", "probability 1"), ("detector D0\nlogical_observable L0", "no mechanisms")])
def test_models_that_are_refused(text, message):
    with pytest.raises(ValueError, match=message):
        ErrorModel(stim.DetectorErrorModel(text))


def test_events_that_are_refused():
    reference = Reference(stim.DetectorErrorModel("error(0.1) D0 D1 L0\nerror(0.1) D1"))
    for events in ([[1]], [[2, 0]], [[1, 0, 0]]):
        with pytest.raises(ValueError):
            reference.certify(events)
    assert len(reference.certify(np.zeros((0, 2)))) == 0


def test_too_many_open_detectors():
    dem = stim.DetectorErrorModel("\n".join(f"error(0.1) D0 D{v} L0" for v in range(1, 200)) + "\n" + "\n".join(f"error(0.1) D{v} D{v + 100}" for v in range(1, 100)))
    with pytest.raises(ValueError, match="open at the same time"):
        Reference(dem)


@pytest.mark.parametrize("setting", ["main", "accurate"])
def test_fast_decoder(setting):
    circuit = surface(5, 5, .004)
    dem = circuit.detector_error_model()
    events, actual = circuit.compile_detector_sampler(seed=2).sample(4000, separate_observables=True)
    flips, p1 = FastDecoder(dem, setting=setting).decode(events)
    assert ((flips == 1) == (p1 > .5)).all()
    c = Reference(dem).certify(events[:150], effort="quick")
    assert (c.decision == flips[:150])[c.certified].mean() > .98
    assert (flips != actual[:, 0]).sum() < .5 * actual.sum()


def test_comparison_counts():
    circuit = surface(p=.02)
    dem = circuit.detector_error_model()
    events, actual = circuit.compile_detector_sampler(seed=3).sample(300, separate_observables=True)
    c = Reference(dem).certify(events)
    best = compare(c, c.decision, actual[:, 0])
    assert best.optimal == best.certified and best.not_optimal == 0 and best.expected_excess[:2] == (0, 0)
    assert best.expected_decoder == pytest.approx(best.expected_best)
    other = c.decision.copy()
    other[::3] ^= 1
    r = compare(c, other, actual[:, 0])
    assert r.not_optimal == c.certified[::3].sum() and r.optimal + r.not_optimal + r.open == r.shots
    for x in (r.expected_decoder, r.expected_best, r.expected_excess):
        assert 0 < x[1] <= x[0] <= x[2]
    # this model is small enough to know the true value
    fired = Reference(dem).model.arrange(events)
    w = np.array([full_recursion(Reference(dem).model, f) for f in fired])
    truth = 1 - w[np.arange(len(w)), other] / w.sum(1)
    assert r.expected_decoder[1] <= truth.sum() <= r.expected_decoder[2] and abs(r.expected_decoder[0] - truth.sum()) < .01 * truth.sum()
    assert r.failures == (other != actual[:, 0]).sum()
    assert r.failures - r.failures_reference == r.decoder_only - r.reference_only
    shots, sure = wrong_shots(c, other)
    assert len(shots) == r.not_optimal and (np.diff(sure) <= 0).all() and (sure > .5).all()
    with pytest.raises(ValueError):
        compare(c, other[:-1])


def test_command_line(tmp_path):
    circuit = surface()
    dem = circuit.detector_error_model()
    events, actual = circuit.compile_detector_sampler(seed=4).sample(60, separate_observables=True)
    dem.to_file(tmp_path / "m.dem")
    stim.write_shot_data_file(data=events, path=str(tmp_path / "e.b8"), format="b8", num_detectors=dem.num_detectors)
    stim.write_shot_data_file(data=actual, path=str(tmp_path / "a.01"), format="01", num_observables=1)

    def run(*a, ok=True):
        p = subprocess.run([sys.executable, "-m", "qecref", *a], cwd=tmp_path, capture_output=True, text=True)
        assert (p.returncode == 0) == ok, p.stderr
        return p.stdout + p.stderr
    run("certify", "m.dem", "e.b8", "-o", "c.csv", "--shots", "10:50")
    whole = Certificates.load(tmp_path / "c.csv")
    assert list(whole.shot) == list(range(10, 50)) and whole.certified.all()
    # an interrupted run, with half a line at the end, is continued
    text = (tmp_path / "c.csv").read_text()
    (tmp_path / "c.csv").write_text(text[:len(text) // 2])
    assert "exists" in run("certify", "m.dem", "e.b8", "-o", "c.csv", "--shots", "10:50", ok=False)
    assert "another" in run("certify", "m.dem", "e.b8", "-o", "c.csv", "--shots", "11:50", "--resume", ok=False)
    run("certify", "m.dem", "e.b8", "-o", "c.csv", "--shots", "10:50", "--resume")
    again = Certificates.load(tmp_path / "c.csv")
    assert [r[:-1] for r in again.rows()] == [r[:-1] for r in whole.rows()]
    run("decode", "m.dem", "e.b8", "-o", "p.b8")
    out = run("compare", "c.csv", "fast=p.b8", "--actual", "a.01", "--json", "r.json")
    assert "shots compared                          40" in out and (tmp_path / "r.json").exists()


def test_all_variants_agree():
    """Other processor variants round differently, so the numbers may differ, but the enclosures must overlap."""
    folder = Path(qecref.__file__).parent
    names = [f.stem[5:] for f in folder.glob("core_*")]
    from qecref.native import _supported
    code = """if 1:
        import stim, qecref
        c = stim.Circuit.generated("surface_code:rotated_memory_x", distance=5, rounds=4, after_clifford_depolarization=.006)
        e = c.compile_detector_sampler(seed=9).sample(25)
        r = qecref.Reference(c.detector_error_model()).certify(e, effort="quick")
        print(*(f"{s},{d},{a!r},{b!r}" for s, d, a, b in zip(r.status, r.decision, r.p1_low.tolist(), r.p1_high.tolist())))"""
    results = []
    for name in _supported():
        assert name in names
        out = subprocess.run([sys.executable, "-c", code], env=dict(os.environ, QECREF_CORE=name), capture_output=True, text=True, check=True).stdout
        results.append([x.split(",") for x in out.split()])
    for other in results[1:]:
        for (s, d, a, b), (s2, d2, a2, b2) in zip(results[0], other):
            assert float(a) <= float(b2) and float(a2) <= float(b)
            assert d == d2 or "certified" not in (s, s2)


DATA = Path(__file__).parent.parent / "dataset"


@pytest.mark.skipif(not (DATA / "SHA256SUMS").exists(), reason="the data set is not here")
@pytest.mark.parametrize("name", ["d5_at_q4_7_X_r10", "d7_at_q6_7_X_r10"])
def test_data_set(name):
    """Certifies a few easy shots again and repeats the comparison with one of Google's decoders."""
    folder = DATA / name
    c = Certificates.load(folder / "certificates.csv")
    reference = Reference(folder / "model.dem")
    assert c.about["model_sha256"] == reference.model.digest and len(c) == 1000
    events = stim.read_shot_data_file(path=str(folder / "detection_events.b8"), format="b8", num_detectors=reference.model.num_detectors)
    easy = np.flatnonzero(c.stage == 1)[:4]
    again = reference.certify(events[easy], easy, effort="quick")
    assert again.certified.all() and (again.decision == c.decision[easy]).all()
    assert (again.p1_low <= c.p1_high[easy]).all() and (c.p1_low[easy] <= again.p1_high).all()
