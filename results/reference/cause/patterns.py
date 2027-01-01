"""What the missing patterns look like, and our decoder with them. See README.md in this folder.

    python patterns.py models EXPERIMENT_FOLDER OUTPUT_FOLDER         models for both halves, and the list of patterns
    python patterns.py decode EXPERIMENT_FOLDER MODELS_FOLDER CUT BEAM PROCESSES SAVED_RUN.npz OUTPUT.npz
"""
import json
import sys
from pathlib import Path

import numpy as np
import stim

from refit_floor import RefitFloor, with_noise

FLOOR = 1e-3
e = Path(sys.argv[2])
name = "_".join(e.parts[-3:])
dem = stim.DetectorErrorModel.from_file(str(e / "decoding_results/correlated_matching_decoder_with_rl_optimized_prior/error_model.dem"))
x = stim.read_shot_data_file(path=str(e / "detection_events.b8"), format="b8", num_detectors=dem.num_detectors).astype(np.uint8)
clean, z, _ = with_noise(dem, x)
if sys.argv[1] == "models":
    from augment import add, search
    out, r = Path(sys.argv[3]), RefitFloor(clean)
    listed = {}
    for cut, least in ((4, 2e-5), (3, 5e-6)):
        for s in (0, 1):
            found = search(r, r.fit_floor(z[1 - s::2], FLOOR), z[1 - s::2], cut=cut, least=least)
            large = RefitFloor(add(clean, found))
            (out / f"{name}_{cut}_{s}.dem").write_text(str(large.model(large.fit_floor(z[1 - s::2], FLOOR))))
            listed[f"{cut}_{s}"] = [([[list(map(int, p)), t] for piece, _ in shape for p, t in piece], sum(o for _, o in shape) % 2, size) for shape, size in found]
    (out / f"{name}.json").write_text(json.dumps(listed))
else:
    from calibration import masses
    folder, cut, program, processes, saved = sys.argv[3], sys.argv[4], sys.argv[5], int(sys.argv[6]), np.load(sys.argv[7])
    dems = [stim.DetectorErrorModel.from_file(f"{folder}/{name}_{cut}_{s}.dem") for s in (0, 1)]
    sent = ~np.isnan(saved["z"][:, 0])
    m = masses(z, dems, program, processes, np.flatnonzero(sent))
    old = np.where(sent, saved["z"][:, 1] > saved["z"][:, 0], saved["co"]) != saved["actual"]
    new = np.where(sent, m[:, 1] > m[:, 0], saved["co"]) != saved["actual"]
    np.savez_compressed(sys.argv[8], z=m, old=old, new=new)
    print(name, cut, "failures before", int(old.sum()), "with the patterns", int(new.sum()), "only old", int((old & ~new).sum()), "only new", int((new & ~old).sum()), flush=True)
