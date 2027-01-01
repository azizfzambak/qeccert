"""Failures of matching for Q and for models with single changes. See README.md in this folder.

    python steps.py EXPERIMENT_FOLDER OUTPUT_FOLDER [null]

null: the real shots are replaced by shots from Q, in which nothing is missing.

Every model is fitted on the other half of the shots. own: decoder and shots from the same model.
by Q: shots from the changed model, decoded with the model before the change (what the change adds to the failures of the old decoder).
"""
import json
import sys
from pathlib import Path

import numpy as np
import pymatching
import stim

from augment import add, search
from calibration import sample
from refit_floor import RefitFloor, with_noise

FLOOR = 1e-3
e = Path(sys.argv[1])
dem = stim.DetectorErrorModel.from_file(str(e / "decoding_results/correlated_matching_decoder_with_rl_optimized_prior/error_model.dem"))
x = stim.read_shot_data_file(path=str(e / "detection_events.b8"), format="b8", num_detectors=dem.num_detectors).astype(np.uint8)
y = stim.read_shot_data_file(path=str(e / "obs_flips_actual.b8"), format="b8", num_observables=1)[:, 0].astype(np.int8)


def bad(x, y, dems):
    out = np.zeros(len(x), bool)
    for s, d in enumerate(dems):
        out[s::2] = pymatching.Matching.from_detector_error_model(d, enable_correlations=True).decode_batch(x[s::2], enable_correlations=True)[:, 0] != y[s::2]
    return out


def row(name, x, dems, decoder=None):
    mx, my = sample(dems, len(x), 10)
    b = bad(x, y, dems)
    v = dict(real=int(b.sum()), own=int(bad(mx, my, dems).sum()), events=float(mx.sum(1).mean()), sign=float(1 - 2 * my.mean()))
    if decoder:
        v["by_Q"] = int(bad(mx, my, decoder).sum())
    out["rows"][name] = v
    return b


out = dict(shots=len(x), sign=float(1 - 2 * y.mean()), events=float(x.sum(1).mean()), rows={})
r = RefitFloor(dem)
row("Q", x, [r.model(r.fit_floor(x[1 - s::2], 0.0)) for s in (0, 1)])
if sys.argv[3:] == ["null"]:
    x, y = sample([r.model(r.fit_floor(x[1 - s::2], 0.0)) for s in (0, 1)], len(x), 50)
    out.update(sign=float(1 - 2 * y.mean()), events=float(x.sum(1).mean()))
clean, z, out["odd"] = with_noise(dem, x)
r = RefitFloor(clean)
theta = [r.fit_floor(z[1 - s::2], FLOOR) for s in (0, 1)]
base = [r.model(t) for t in theta]
out["events_clean"] = float(z.sum(1).mean())
row("floor and noisy detectors", z, base)
out["found"] = {}
for cut, least in ((4.0, 2e-5), (3.0, 5e-6)):
    found = [search(r, theta[s], z[1 - s::2], cut=cut, least=least) for s in (0, 1)]
    large = [RefitFloor(add(clean, f)) for f in found]
    dems = [l.model(l.fit_floor(z[1 - s::2], FLOOR)) for s, l in enumerate(large)]
    out["found"][f"{cut:g}"] = [len(f) for f in found]
    row(f"missing patterns added, {cut:g} s.e.", z, dems, base)
name = "_".join(e.parts[-3:])
(Path(sys.argv[2]) / (name + ".json")).write_text(json.dumps(out))
print(name, "done", flush=True)
