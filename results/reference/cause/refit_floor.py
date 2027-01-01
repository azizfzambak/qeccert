"""refit_parity.py with an absolute floor on the width of the pull toward the published rates, and with rates of their own for
detectors that fire far too often. See README.md in this folder."""
import numpy as np
import scipy.sparse as sp
import stim
from scipy.optimize import minimize

from refit import CANDIDATE, SETTINGS, Refit


class RefitFloor(Refit):
    def fit_floor(self, events, floor, width=SETTINGS[0], noise_floor=SETTINGS[1]):
        mean, n = self.moments(events)
        ok = mean > 0.05
        y = -np.log(mean[ok])
        w = 1 / np.sqrt((1 - mean[ok] ** 2) / (mean[ok] ** 2 * n[ok]) + (noise_floor * np.maximum(y, 0.05)) ** 2)
        scale = np.maximum(width * self.theta0, floor)
        a = sp.diags(w) @ self.matrix[ok] @ sp.diags(scale)
        b = w * (y - self.matrix[ok] @ self.theta0)
        gram, right = (a.T @ a).toarray() + np.identity(len(scale)), a.T @ b
        size = 1 / np.sqrt(np.diag(gram))
        gram, right = gram * size * size[:, None], right * size
        low = (-0.999 * self.theta0 / scale - 1e-12) / size
        r = minimize(lambda v: (v @ (g := gram @ v) / 2 - right @ v, g - right), np.zeros(len(scale)), jac=True, method="L-BFGS-B",
                     bounds=[(l, None) for l in low], options=dict(maxiter=20000, maxfun=30000, maxcor=50, ftol=1e-14, gtol=1e-6))
        return self.theta0 + scale * r.x * size

    def misfit(self, theta, events):
        """Mean squared error of the log parity means on other shots, in units of the sampling error (1 = perfect)."""
        mean, n = self.moments(events)
        ok = mean > 0.05
        var = (1 - mean[ok] ** 2) / (mean[ok] ** 2 * n[ok])
        z = (-np.log(mean[ok]) - self.matrix[ok] @ theta) ** 2 / var
        return float(np.median(z)), float(np.minimum(z, 100).mean())


def odd_detectors(x):
    """Detectors that fire in more than 25 % of the shots: treated as noisy records with a rate of their own."""
    return np.flatnonzero(x.mean(0) > 0.25)


def with_noise(dem, x):
    """Each such detector gets a single-detector mechanism, before the fit. One that fires in more than half of the shots is
    inverted first. Returns the model and the events."""
    odd = odd_detectors(x)
    out, x = dem.flattened(), x.copy()
    for v in odd:
        if x[:, v].mean() > 0.5:
            x[:, v] ^= 1
        out.append("error", 0.2, [stim.target_relative_detector_id(int(v))])
    return out, x, len(odd)
