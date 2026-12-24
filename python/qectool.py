"""Simulation, quantisation and file writing around qeccheck.

Everything here is untrusted for the integer-weight claims. For claims about real log-likelihood
weights, `quantise` is part of the trusted base (`RoundsDown` in Quantize.lean assumes that it rounds down).
"""
from __future__ import annotations

import hashlib
import subprocess
import sys
from dataclasses import dataclass
from decimal import ROUND_FLOOR, Decimal, getcontext
from pathlib import Path

import numpy as np
import pymatching
import stim

getcontext().prec = 60
ROOT = Path(__file__).resolve().parent.parent
EXE = ".exe" if sys.platform == "win32" else ""
CHECK = ROOT / f"lean/.lake/build/bin/qeccheck{EXE}"
CERTIFY = ROOT / f"certifier/certify{EXE}"


@dataclass(frozen=True)
class Mechanism:
    dets: tuple[int, ...]
    obs: tuple[int, ...]
    weight: int  # doubled integer weight


@dataclass(frozen=True)
class Model:
    m: int
    k: int
    mechs: tuple[Mechanism, ...]

    def text(self) -> str:
        rows = [f"e {e.weight} {_counted(e.dets)} {_counted(e.obs)}" for e in self.mechs]
        return "\n".join(["qecdem 1", f"dims {self.m} {len(self.mechs)} {self.k}", *rows, "end", ""])


def _counted(xs) -> str:
    return " ".join(map(str, [len(xs), *xs]))


def quantise(p: Decimal, step: Decimal, scale: Decimal = Decimal(1), up: bool = False) -> int:
    """Doubled floor(scale * log((1-p)/p) / step), or ceiling if `up`, refusing to guess next to an integer."""
    if p == Decimal("0.5"):
        return 0            # log 1 = 0 exactly
    if not 0 < p < Decimal("0.5"):
        raise ValueError(f"probability {p} outside (0, 1/2)")
    q = scale * ((1 - p) / p).ln() / step
    lo = (q - Decimal("1e-40")).to_integral_value(ROUND_FLOOR)
    hi = (q + Decimal("1e-40")).to_integral_value(ROUND_FLOOR)
    if lo != hi:
        raise ValueError("weight too close to a rounding boundary")
    return 2 * (int(lo) + up)


def probabilities(source: stim.Circuit | stim.DetectorErrorModel) -> tuple[int, int, dict]:
    """Decompose with Stim and merge equal components as independent events: detectors, observables, probabilities."""
    if isinstance(source, stim.Circuit):
        source = source.detector_error_model(decompose_errors=True)
    dem = source.flattened()
    prob: dict[tuple, Decimal] = {}
    for ins in dem:
        if ins.type != "error":
            continue
        p = Decimal(ins.args_copy()[0])
        for part in ins.target_groups():
            d: set[int] = set()
            o: set[int] = set()
            for t in part:
                (d if t.is_relative_detector_id() else o).symmetric_difference_update({t.val})
            if len(d) > 2:
                raise ValueError("decomposition is not graphlike")
            if d or o:
                key = (tuple(sorted(d)), tuple(sorted(o)))
                q = prob.get(key, Decimal(0))
                half = Decimal("0.5")       # exact, where the formula would round at the last digit
                prob[key] = half if half in (p, q) else p * (1 - q) + q * (1 - p)
    return source.num_detectors, source.num_observables, {k: p for k, p in sorted(prob.items()) if p}


def graphlike(source: stim.Circuit | stim.DetectorErrorModel, step: str = "0.1") -> Model:
    """The model with quantised weights."""
    m, k, prob = probabilities(source)
    return Model(m, k, tuple(Mechanism(d, o, quantise(p, Decimal(step))) for (d, o), p in prob.items()))


def box(sources: list, step: str, rescale: bool = True) -> tuple[Model, Model, list[float]]:
    """Smallest box of integer weights that contains all given models of one circuit, each up to a positive factor.

    The factor changes no comparison between faults, so it is free. It is chosen as the median ratio to the first model;
    any other choice is sound too, and only makes the box larger or smaller.
    """
    parts = [probabilities(s) for s in sources]
    m, k, first = parts[0]
    if any((a, b, list(c)) != (m, k, list(first)) for a, b, c in parts):
        raise ValueError("the models do not have the same mechanisms")
    log = np.array([[float(((1 - p) / p).ln()) for p in c.values()] for _, _, c in parts])
    ok = (log > 0).all(axis=0)
    scale = [float(np.median(log[0, ok] / l[ok])) if rescale else 1.0 for l in log]
    scale[0] = 1.0
    s = Decimal(step)
    ends = [[quantise(p, s, Decimal(c), up) for p in part[2].values()] for part, c in zip(parts, scale) for up in (False, True)]
    lo, hi = np.min(ends[::2], axis=0), np.max(ends[1::2], axis=0)
    build = lambda w: Model(m, k, tuple(Mechanism(d, o, int(x)) for (d, o), x in zip(first, w)))
    return build(lo), build(hi), scale


def memory(d: int, p: float, rounds: int | None = None, basis: str = "z") -> stim.Circuit:
    return stim.Circuit.generated(
        f"surface_code:rotated_memory_{basis}", distance=d, rounds=rounds or d,
        after_clifford_depolarization=p, before_round_data_depolarization=p,
        before_measure_flip_probability=p, after_reset_flip_probability=p,
    )


def decoder(model: Model) -> pymatching.Matching:
    """PyMatching on the same integer weights; its output is the mechanism set, i.e. a witness."""
    g = pymatching.Matching()
    for j, e in enumerate(model.mechs):
        kw = dict(fault_ids={j}, weight=e.weight, merge_strategy="smallest-weight")
        if len(e.dets) == 2:
            g.add_edge(*e.dets, **kw)
        elif len(e.dets) == 1:
            g.add_boundary_edge(e.dets[0], **kw)
    return g


def class_oracle(model: Model) -> pymatching.Matching:
    """Second implementation of class-wise minimum weight: the observable is made a detector.

    Works when every mechanism that flips the observable touches at most one detector.
    """
    g = pymatching.Matching()
    for e in model.mechs:
        nodes = [*e.dets, *(model.m + o for o in e.obs)]
        kw = dict(weight=e.weight, merge_strategy="smallest-weight")
        if len(nodes) == 2:
            g.add_edge(*nodes, **kw)
        elif len(nodes) == 1:
            g.add_boundary_edge(nodes[0], **kw)
        else:
            raise ValueError("needs a twist")
    return g


def shots_text(fired: list, preds: list) -> str:
    return "\n".join(
        ["qecshots 1", *(f"s {_counted(f)} {_counted(p)}" for f, p in zip(fired, preds)), "end", ""]
    )


def write_inputs(out: Path, model: Model, fired: list, preds: list, witnesses: list | None,
                 upper: Model | None = None):
    out.mkdir(parents=True, exist_ok=True)
    (out / "model.dem").write_text(model.text(), encoding="utf-8", newline="\n")
    (out / "shots.txt").write_text(shots_text(fired, preds), encoding="utf-8", newline="\n")
    (out / "witness.txt").unlink(missing_ok=True)      # `certify` would use a stale one
    (out / "upper.dem").unlink(missing_ok=True)
    if upper is not None:
        (out / "upper.dem").write_text(upper.text(), encoding="utf-8", newline="\n")
    if witnesses is not None:
        (out / "witness.txt").write_text("".join(_counted(w) + "\n" for w in witnesses), encoding="utf-8", newline="\n")


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def certify(out: Path, *flags: str) -> None:
    """With a file upper.dem next to model.dem, a certificate for robust verdicts."""
    up = out / "upper.dem"
    if up.exists():
        flags = (*flags, "--upper", str(up), sha(up))
    w = out / "witness.txt"
    subprocess.run(
        [CERTIFY, out / "model.dem", out / "shots.txt", w if w.exists() else "-", sha(out / "model.dem"),
         sha(out / "shots.txt"), out / "cert.txt", out / "stats.csv", *flags], check=True)


def check(out: Path, *flags: str) -> tuple[int, str, str]:
    up = out / "upper.dem"
    r = subprocess.run([CHECK, out / "model.dem", out / "shots.txt", out / "cert.txt", *([up] if up.exists() else []), *flags],
                       capture_output=True, text=True)
    return r.returncode, r.stdout, r.stderr


def sample_all(circuit: stim.Circuit, n: int, seed: int) -> tuple[np.ndarray, np.ndarray]:
    """All shots up to the n-th one with a non-trivial syndrome, and their true observable flips."""
    s = circuit.compile_detector_sampler(seed=seed)
    ds, os, have = [], [], 0
    while have < n:
        d, o = s.sample(max(2000, n), separate_observables=True)
        ds.append(d); os.append(o); have += int(d.any(axis=1).sum())
    d, o = np.concatenate(ds), np.concatenate(os)
    end = np.flatnonzero(d.any(axis=1))[n - 1] + 1
    return d[:end], o[:end]


def sample(circuit: stim.Circuit, n: int, seed: int) -> tuple[np.ndarray, np.ndarray]:
    """n shots with a non-trivial syndrome, their true observable flips."""
    d, o = sample_all(circuit, n, seed)
    keep = d.any(axis=1)
    return d[keep], o[keep]


def verdicts(text: str) -> list[list[str]]:
    return [l.split()[1:] for l in text.splitlines() if l[0] != "#"]


def packing_value(text: str) -> int:
    """Sum of the multiplicities of a packing in any form of docs/FORMAT.md. If the checker accepted it, this is its value."""
    t, i, total = text.split(), 0, 0
    while i < len(t):
        kind, count = t[i], int(t[i + 1])
        i += 2
        for _ in range(count):
            i += kind == "T"
            total += int(t[i])
            i += 2 + int(t[i + 1])
    return total


def real_margin(ver: list[list[str]], step: str) -> np.ndarray:
    """Per shot, the margin left for the unrounded weights (theorems `correct_real`, `wrong_real`).

    correct: lower bound on the gap; wrong: how much lighter the counterexample is than the reported class.
    A verdict carries over to the unrounded weights if its margin is positive. Other verdicts give -inf.
    Uses only numbers that the checker printed: `correct Γ w size flag` and `wrong w Λ size`.
    """
    res = np.full(len(ver), -np.inf)
    for i, x in enumerate(ver):
        if x[0] in ("correct", "wrong"):
            a, b, size = map(int, x[1:4])
            res[i] = (abs(a - b) - 2 * size) / 2 * float(step)
    return res


def fault_weights(model: Model, dets: np.ndarray, path: Path) -> np.ndarray:
    """Weights of the explicit class-0 and class-1 faults that the generator lists, after checking syndrome
    and class of each here. Shape (shots, 2); a missing fault gives -1."""
    masks = [(sum(1 << d for d in e.dets) | (len(e.obs) << model.m), e.weight) for e in model.mechs]
    want = [sum(1 << int(i) for i in np.flatnonzero(r)) for r in dets]
    res = np.full((len(dets), 2), -1, dtype=np.int64)
    with path.open() as f:
        for i, s in enumerate(want):
            for c in (0, 1):
                l = f.readline().split()
                if l == ["-"]:
                    continue
                x = w = 0
                for j in map(int, l[1:]):
                    x ^= masks[j][0]; w += masks[j][1]
                if x != s | (c << model.m):
                    raise ValueError(f"shot {i}: listed fault has the wrong syndrome or class")
                res[i, c] = w
    return res


def decode(model: Model, dets: np.ndarray) -> tuple[list, list, list]:
    """Fired lists, predictions and witnesses from PyMatching."""
    faults = decoder(model).decode_batch(dets)
    n = len(model.mechs)
    faults = np.pad(faults, ((0, 0), (0, n - faults.shape[1])))
    L = np.zeros((n, model.k), dtype=np.uint8)
    for j, e in enumerate(model.mechs):
        L[j, list(e.obs)] = 1
    pred = faults.astype(np.int64) @ L % 2
    idx = lambda a: [np.flatnonzero(r).tolist() for r in a]
    return idx(dets), idx(pred), idx(faults)
