"""Error models: from Stim's format to the arrays that the compiled part reads."""
import hashlib
import os

import numpy as np
import stim


class ErrorModel:
    """A detector error model and one of its logical observables.

    Mechanisms that flip the same detectors and the same observable are merged. Suggested decompositions (`^`) are joined:
    the full mechanisms count, not their graphlike parts. The other observables, if any, are summed over.
    """

    def __init__(self, dem, observable=None):
        if isinstance(dem, (str, os.PathLike)):
            dem = stim.DetectorErrorModel.from_file(os.fspath(dem))
        if dem.num_observables == 0:
            raise ValueError("the error model has no logical observable")
        if observable is None and dem.num_observables > 1:
            raise ValueError(f"the error model has {dem.num_observables} logical observables: choose one with observable=...")
        self.observable = 0 if observable is None else int(observable)
        if not 0 <= self.observable < dem.num_observables:
            raise ValueError(f"the error model has no observable {self.observable}")
        self.num_detectors, self.num_observables = dem.num_detectors, dem.num_observables

        merged, apart = {}, []
        for ins in dem.flattened():
            if ins.type != "error":
                continue
            dets, flip = set(), 0
            for t in ins.targets_copy():
                if t.is_relative_detector_id():
                    dets ^= {t.val}
                elif t.is_logical_observable_id() and t.val == self.observable:
                    flip ^= 1
            q = ins.args_copy()[0]
            if q == 0 or not (dets or flip):
                continue
            if not dets:
                raise ValueError("a mechanism flips the observable without any detector: no decoder can see it, remove it from the model")
            if q >= 1:
                raise ValueError("a mechanism has probability 1: apply it to the detectors and the observable instead")
            key = tuple(sorted(dets)), flip
            p = merged.get(key, 0.0)
            both = p * (1 - q) + q * (1 - p)
            if both <= 0.5:
                merged[key] = both
            else:                                  # near 1 the rounding of a merged probability would matter
                apart.append((key, q))
        rows = [*merged.items(), *apart]
        if not rows:
            raise ValueError("the error model has no mechanisms")
        self.logical = np.array([k[1] for k, _ in rows], np.uint8)
        self.probability = np.array([p for _, p in rows])
        self.begin = np.cumsum([0, *(len(k[0]) for k, _ in rows)], dtype=np.int32)
        flat = np.array([v for k, _ in rows for v in k[0]], np.int32)
        # Of the numbers, not of the text: Stim writes small numbers differently on Windows.
        self.digest = hashlib.sha256(b"".join(a.tobytes() for a in (np.array([self.num_detectors], np.int32), self.logical, self.probability, self.begin, flat))).hexdigest()
        self.order, self.open_detectors = self._order(dem, flat)
        place = np.empty(self.num_detectors, np.int32)
        place[self.order] = np.arange(self.num_detectors)
        self.detectors = place[flat]

    def _order(self, dem, flat):
        """Detectors in the order of the recursion: Stim's own order, or sorted by one coordinate, whichever keeps fewest open."""
        n = self.num_detectors
        orders = [np.arange(n)]
        where = dem.get_detector_coordinates()
        width = min((len(c) for c in where.values()), default=0)
        if width:
            c = np.array([where.get(v, [0.0] * width)[:width] for v in range(n)])
            orders += [np.argsort(c[:, k], kind="stable") for k in reversed(range(width))]
        return min(((o, self._open(o, flat)) for o in orders), key=lambda x: x[1])

    def _open(self, order, flat):
        place = np.empty(len(order), np.int64)
        place[order] = np.arange(len(order))
        at = place[flat]
        first = np.repeat(np.minimum.reduceat(at, self.begin[:-1]), np.diff(self.begin))
        start = np.arange(len(order))
        np.minimum.at(start, at, first)
        change = np.zeros(len(order) + 1, np.int64)
        np.add.at(change, start, 1)
        change[1:] -= 1
        return int(np.cumsum(change[:-1]).max())

    def arrange(self, events):
        """Detection events (shots x detectors, 0/1) in the order of the recursion."""
        events = np.asarray(events)
        if events.ndim == 1:
            events = events[None]
        if events.ndim != 2 or events.shape[1] != self.num_detectors:
            raise ValueError(f"detection events must have {self.num_detectors} columns, not shape {events.shape}")
        if events.dtype != bool and not np.isin(events, (0, 1)).all():
            raise ValueError("detection events must be 0 or 1, one column per detector")
        return np.ascontiguousarray(events[:, self.order], np.uint8)
