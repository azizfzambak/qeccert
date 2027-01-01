"""Failures of matching with Q fitted under a weaker pull toward the published rates.

    python floor.py EXPERIMENT_FOLDER OUTPUT_FOLDER
"""
import json
import sys
from pathlib import Path

import numpy as np
import pymatching
import stim

from calibration import sample
from refit_floor import RefitFloor, odd_detectors, with_noise

FLOORS = (0.0, 3e-4, 1e-3, 3e-3, 1e-2)
e = Path(sys.argv[1])
dem = stim.DetectorErrorModel.from_file(str(e / "decoding_results/correlated_matching_decoder_with_rl_optimized_prior/error_model.dem"))
x = stim.read_shot_data_file(path=str(e / "detection_events.b8"), format="b8", num_detectors=dem.num_detectors).astype(np.uint8)
y = stim.read_shot_data_file(path=str(e / "obs_flips_actual.b8"), format="b8", num_observables=1)[:, 0].astype(np.int8)
bad = lambda x, y, dems: sum(int((pymatching.Matching.from_detector_error_model(d, enable_correlations=True).decode_batch(x[s::2], enable_correlations=True)[:, 0] != y[s::2]).sum()) for s, d in enumerate(dems))
r = RefitFloor(dem)
odd = odd_detectors(x)
out = dict(shots=len(x), odd=len(odd), rows=[])
for f in FLOORS:
    theta = [r.fit_floor(x[1 - s::2], f) for s in (0, 1)]
    fit = np.mean([r.misfit(theta[s], x[s::2]) for s in (0, 1)], 0)
    dems = [r.model(t) for t in theta]
    for noisy in (False, True) if len(odd) else (False,):
        if noisy:
            dems = [with_noise(d, odd, x[1 - s::2]) for s, d in enumerate(dems)]
        mx, my = sample(dems, len(x), 10)
        out["rows"].append([f, noisy, *fit, bad(x, y, dems), bad(mx, my, dems), float(1 - 2 * y.mean()), float(1 - 2 * my.mean())])
name = "_".join(e.parts[-3:])
(Path(sys.argv[2]) / (name + ".json")).write_text(json.dumps(out))
print(name, *("\n   floor %g noisy detectors %s: misfit median %.2f mean %.2f, failures real %d model %d, mean logical sign %.3f %.3f" % tuple(v) for v in out["rows"]), flush=True)
