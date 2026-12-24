"""Audit the two exact matching tools on any directory with circuit.stim (or model.dem), dets.b8 and obs.b8.

    python hardware_other.py OUT.json SHOTS DIR...

One observable. Verdicts are relative to the graphlike decomposition of the given model. No published predictions are involved.
"""
import json
import sys
from pathlib import Path

import numpy as np
import pymatching
import stim

import hardware2024 as h
import qectool as q


def audit(e, shots):
    dem = (stim.DetectorErrorModel.from_file(str(e / "model.dem")) if (e / "model.dem").exists()
           else stim.Circuit.from_file(str(e / "circuit.stim")).detector_error_model(decompose_errors=True))
    model = q.graphlike(dem, h.STEP)
    dets = stim.read_shot_data_file(path=str(e / "dets.b8"), format="b8", num_detectors=dem.num_detectors)[:shots]
    obs = stim.read_shot_data_file(path=str(e / "obs.b8"), format="b8", num_observables=dem.num_observables)[:shots, 0].astype(int)
    pm = pymatching.Matching.from_detector_error_model(dem).decode_batch(dets)[:, 0].astype(int)
    fb = h.fusion(model, dets)
    kind, margin, tight = h.certify(model, dets, pm)
    diff = np.flatnonzero(pm != fb)
    pairs = {}
    if len(diff):
        k2, m2, t2 = h.certify(model, dets[diff], fb[diff])
        tight += t2 - len(diff)
        for i, k, m in zip(diff, k2, m2):
            key = f"pymatching {kind[i]}{'' if margin[i] > 0 else ' (not transferred)'}, fusion-blossom {k}{'' if m > 0 else ' (not transferred)'}"
            pairs[key] = pairs.get(key, 0) + 1
    real = margin > 0
    parallel = len(model.mechs) - len({m.dets for m in model.mechs})
    return dict(experiment="/".join(e.parts[-2:]), shots=len(dets), detectors=model.m, mechanisms=len(model.mechs), parallel_edges=parallel,
                fired_mean=round(float(dets.sum(axis=1).mean()), 2), tight=int(tight), correct_real=int(((kind == "correct") & real).sum()),
                wrong=int((kind == "wrong").sum()), wrong_real=int(((kind == "wrong") & real).sum()), radius=int((kind == "radius").sum()),
                open=int((~real).sum()), tools_disagree=pairs, logical_errors=int((pm != obs).sum()))


if __name__ == "__main__":
    res = []
    for d in sys.argv[3:]:
        try:
            r = audit(Path(d), int(sys.argv[2]))
        except Exception as x:
            r = dict(experiment="/".join(Path(d).parts[-2:]), failed=f"{type(x).__name__}: {x}"[:300])
        res.append(r)
        print(json.dumps(r), flush=True)
        Path(sys.argv[1]).write_text(json.dumps(res, indent=1), encoding="utf-8", newline="\n")
