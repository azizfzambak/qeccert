"""The most likely decision for each shot, with a bound that shows it, and the fast decoder."""
import csv
import os
from collections import deque
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field

import numpy as np

from . import native
from .model import ErrorModel

# bits, sets, states, pruning level, selection rounds. A shot goes to the next stage only while it is open.
STAGES = np.array([[12, 1, 1000, 1e-5, 0], [14, 1, 5000, 1e-6, 2], [16, 1, 30000, 1e-7, 2],
                   [17, 1, 60000, 1e-8, 1], [18, 1, 120000, 1e-8, 1], [20, 1, 300000, 1e-9, 0]], float)
EFFORT = {"quick": 2, "standard": 4, "thorough": 6}
# sweeps, scale, damping, gate, width, eps, cut, margin, and width, eps, gate of the second attempt
FAST = {"main": np.array([2, .625, 0, 9, 100, 1e-4, 1e-3, 2, 500, 1e-5, 12]),
        "accurate": np.array([2, .625, 0, 9, 200, 1e-5, 1e-4, 2, 1000, 1e-6, 12])}
MARGIN = 1e-9                # as in certify.cpp


@dataclass
class Certificates:
    """One entry per shot. `status`: "certified", "open" (no proof found, `decision` is a guess) or "impossible" (no fault set
    explains the detection events). `p1_low` and `p1_high` enclose the probability, given the detection events and under the
    model, that the observable was flipped. `mass` is the kept weight of class 0 and 1, `charge` bounds the lost weight."""
    shot: np.ndarray
    status: np.ndarray
    decision: np.ndarray
    p1_low: np.ndarray
    p1_high: np.ndarray
    mass_0: np.ndarray
    mass_1: np.ndarray
    charge_0: np.ndarray
    charge_1: np.ndarray
    stage: np.ndarray
    seconds: np.ndarray
    about: dict = field(default_factory=dict)

    COLUMNS = ("shot", "status", "decision", "p1_low", "p1_high", "mass_0", "mass_1", "charge_0", "charge_1", "stage", "seconds")

    @property
    def certified(self):
        return self.status == "certified"

    def __len__(self):
        return len(self.shot)

    @classmethod
    def from_rows(cls, rows, about):
        types = dict(shot=np.int64, status="U10", decision=np.int8, stage=np.int8)
        columns = list(zip(*rows)) or [()] * len(cls.COLUMNS)
        return cls(*(np.array(c, types.get(n, float)) for n, c in zip(cls.COLUMNS, columns)), about=about)

    def rows(self):
        return zip(*(getattr(self, n).tolist() for n in self.COLUMNS))

    def save(self, path):
        with open(path, "w", newline="", encoding="utf-8") as f:
            write_head(f, self.about)
            for row in self.rows():
                write_row(f, row)

    @classmethod
    def load(cls, path):
        with open(path, newline="", encoding="utf-8") as f:
            about, head = {}, None
            for line in f:
                if not line.startswith("#"):
                    head = tuple(line.strip().split(","))
                    break
                key, _, value = line[1:].partition("=")
                about[key.strip()] = value.strip()
            if head != cls.COLUMNS:
                raise ValueError(f"{path} is not a file of certificates")
            # a run that was stopped may leave half a line at the end
            rows = [r for r in csv.reader(x for x in f if x.endswith("\n")) if len(r) == len(head)]
        return cls.from_rows(rows, about)


def write_head(f, about):
    f.writelines(f"# {k} = {v}\n" for k, v in about.items())
    f.write(",".join(Certificates.COLUMNS) + "\n")


def write_row(f, row):
    f.write(",".join(f"{x:.3f}" if n == "seconds" else repr(x) if isinstance(x, float) else str(x)
                     for n, x in zip(Certificates.COLUMNS, row)) + "\n")


def _row(shot, out):
    z, d = out[:2], out[2:4]
    if not (z + d).any():
        return shot, "impossible", 0, 0.0, 1.0, 0.0, 0.0, 0.0, 0.0, int(out[5]), float(out[6])
    if not np.isfinite(z + d).all():                                  # numbers too large for the format: nothing is known
        return shot, "open", int(z[1] > z[0]), 0.0, 1.0, *map(float, z), *map(float, d), int(out[5]), float(out[6])
    low, high = np.where(out[7:9] > 0, z, 0) * (1 - 2 * MARGIN), (z + d) * (1 + 2 * MARGIN)      # wide enough for the rounding of these lines, too
    p1_low = float(low[1] / (low[1] + high[0])) if low[1] > 0 else 0.0
    p1_high = float(high[1] / (high[1] + low[0])) if high[1] > 0 else 0.0
    return (shot, "certified" if out[4] else "open", int(z[1] > z[0]), p1_low * (1 - 1e-12), min(1.0, p1_high * (1 + 1e-12)),
            *map(float, z), *map(float, d), int(out[5]), float(out[6]))


def _in_order(jobs, work, items):
    """Results in the order of the items, without queueing all of them at once."""
    with ThreadPoolExecutor(jobs) as pool:
        waiting = deque()
        try:
            for item in items:
                waiting.append(pool.submit(work, item))
                if len(waiting) >= 100 * jobs:         # far ahead, because single shots can take minutes
                    yield waiting.popleft().result()
            while waiting:
                yield waiting.popleft().result()
        finally:
            for w in waiting:
                w.cancel()


class Reference:
    """Certified most likely decisions for one error model.

    >>> reference = Reference("model.dem")
    >>> result = reference.certify(events)        # shots x detectors
    >>> result.decision[result.certified]
    """

    def __init__(self, model, observable=None):
        self.model = model if isinstance(model, ErrorModel) else ErrorModel(model, observable)
        self._handle = native.Handle(self.model, fast=False)

    def stream(self, events, shots=None, effort="thorough", jobs=None):
        """Yields one row per shot, in order, as soon as it is known. `shots` are the numbers written into the rows."""
        stages = STAGES[:EFFORT[effort]] if isinstance(effort, str) else np.asarray(effort, float).reshape(-1, 5).copy()
        fired = self.model.arrange(events)
        shots = range(len(fired)) if shots is None else [int(s) for s in shots]
        if len(shots) != len(fired):
            raise ValueError("one shot number per row of events is needed")
        return _in_order(jobs or os.cpu_count() or 1, lambda i: _row(shots[i], native.certify(self._handle, fired[i], stages)), range(len(fired)))

    def certify(self, events, shots=None, effort="thorough", jobs=None):
        return Certificates.from_rows(list(self.stream(events, shots, effort, jobs)), self.about(effort))

    def about(self, effort):
        from . import __version__
        return {"qecref": __version__, "model_sha256": self.model.digest, "observables": self.model.num_observables,
                "observable": self.model.observable, "effort": effort if isinstance(effort, str) else "custom"}


class FastDecoder:
    """The fast decoder of this project: close to the most likely decision, without any proof. Needs no training data."""

    def __init__(self, model, observable=None, setting="accurate"):
        self.model = model if isinstance(model, ErrorModel) else ErrorModel(model, observable)
        self.settings = FAST[setting]
        self._handle = native.Handle(self.model, fast=True)

    def decode(self, events, jobs=None):
        """Predicted flips (0/1) and, per shot, an estimate of the probability of a flip."""
        fired = self.model.arrange(events)
        parts = [fired[i:i + 500] for i in range(0, len(fired), 500)]
        rows = list(_in_order(jobs or os.cpu_count() or 1, lambda x: native.decode(self._handle, x, self.settings), parts))
        z = np.concatenate(rows) if rows else np.empty((0, 3))
        return (z[:, 1] > z[:, 0]).astype(np.uint8), z[:, 1]
