"""How far a decoder is from the most likely decision, with bounds that hold for all shots, also the open ones."""
import math
from dataclasses import asdict, dataclass

import numpy as np


@dataclass
class Comparison:
    shots: int
    certified: int                # shots whose most likely decision is proven
    optimal: int                  # ... and the decoder decided the same
    not_optimal: int              # ... and the decoder decided otherwise
    open: int                     # no proof, or an impossible shot
    # Expected number of failures on these shots under the model, as proven intervals
    expected_decoder: tuple
    expected_best: tuple          # of the most likely decision; no decoder can have fewer
    expected_excess: tuple        # the difference
    # With the true flips only
    failures: int | None = None
    failures_reference: int | None = None                # of the reference, with its guess on the open shots
    decoder_only: int | None = None                      # shots where only the decoder failed
    reference_only: int | None = None
    sigma: float | None = None    # observed failures of the reference minus expected ones, in standard deviations of the model

    def as_dict(self):
        return asdict(self)

    def __str__(self):
        def span(x):
            return f"{x[0]:.2f}" if x[1] - x[0] < 0.005 else f"{x[0]:.2f} to {x[1]:.2f}"
        n = self.shots
        lines = [f"shots compared                          {n}",
                 f"most likely decision proven             {self.certified} ({self.certified / n:.1%})",
                 f"  decoder agrees                        {self.optimal}",
                 f"  decoder is proven not optimal         {self.not_optimal}",
                 f"no proof                                {self.open}",
                 "expected failures under the model",
                 f"  this decoder                          {span(self.expected_decoder)}",
                 f"  best possible                         {span(self.expected_best)}",
                 f"  avoidable                             {span(self.expected_excess)}"]
        if self.failures is not None:
            lines += ["observed failures",
                      f"  this decoder                          {self.failures}",
                      f"  reference                             {self.failures_reference}",
                      f"  only decoder / only reference         {self.decoder_only} / {self.reference_only}",
                      f"  reference against the model           {self.sigma:+.1f} standard deviations"]
        return "\n".join(lines)


def compare(certificates, predictions, actual=None):
    """`predictions` and `actual`: one 0/1 per shot, for the shots of `certificates` in their order."""
    c, n = certificates, len(certificates)
    if not n:
        raise ValueError("there are no shots to compare")

    def bits(x, name):
        x = np.asarray(x)
        if x.shape != (n,) or not np.isin(x, (0, 1)).all():
            raise ValueError(f"{name}: one 0 or 1 per shot is needed, for {n} shots")
        return x.astype(np.int8)
    d = bits(predictions, "predictions")
    low, high = np.where(d == 1, 1 - c.p1_high, c.p1_low), np.where(d == 1, 1 - c.p1_low, c.p1_high)      # that the decoder fails
    best_low = np.minimum(c.p1_low, 1 - c.p1_high)
    best_high = np.where((c.p1_low <= .5) & (c.p1_high >= .5), .5, np.minimum(c.p1_high, 1 - c.p1_low))
    ok = c.certified

    def total(a, b):
        return max(0.0, float(a.sum())), float(b.sum())
    r = Comparison(n, int(ok.sum()), int((ok & (d == c.decision)).sum()), int((ok & (d != c.decision)).sum()), int((~ok).sum()),
                   total(low, high), total(best_low, best_high), total(np.maximum(0, 2 * low - 1), np.maximum(0, 2 * high - 1)))
    if actual is not None:
        a = bits(actual, "actual flips")
        mine, theirs = c.decision != a, d != a
        r.failures, r.failures_reference = int(theirs.sum()), int(mine.sum())
        r.decoder_only, r.reference_only = int((theirs & ~mine).sum()), int((mine & ~theirs).sum())
        p1 = (c.p1_low + c.p1_high) / 2
        fail = np.where(c.decision == 1, 1 - p1, p1)
        spread = math.sqrt((fail * (1 - fail)).sum())
        r.sigma = float((mine.sum() - fail.sum()) / spread) if spread else 0.0
    return r


def wrong_shots(certificates, predictions):
    """Numbers of the shots on which the decoder is proven not to have taken the most likely decision, the worst first."""
    c, d = certificates, np.asarray(predictions)
    bad = np.flatnonzero(c.certified & (d != c.decision))
    sure = np.maximum(c.p1_low, 1 - c.p1_high)[bad]
    order = np.argsort(-sure, kind="stable")
    return c.shot[bad[order]], sure[order]
