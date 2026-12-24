"""Second look at the shots on which the two exact matching tools disagree, with a rounding step of 1e-12.

    python disputed.py DATA RESULT.json...

RESULT files come from hardware2024.py. Each gets an entry `disputed_fine`: per shot the verdict on either prediction and the
margin that is proven for the unrounded weights (null: not carried over). `radius` on both sides is a tie of the rounded model.
"""
import json
import sys
from pathlib import Path

import numpy as np
import pymatching
import stim

import hardware2024 as h
import qectool as q

FINE = "0.000000000001"


def main(data, path):
    r = json.loads(Path(path).read_text(encoding="utf-8"))
    e = Path(data) / r["experiment"]
    x = r["exact_tools"]
    shots = [v["shot"] for v in x.get("verdicts", [])]
    if x["in_sample"] or shots:
        dem = stim.DetectorErrorModel.from_file(str(next((e / "decoding_results").glob(f"*_{r['prior']}_prior")) / "error_model.dem"))
        dets = stim.read_shot_data_file(path=str(e / "detection_events.b8"), format="b8", num_detectors=dem.num_detectors)
        if x["in_sample"]:
            d = dets[:r["shots"]]
            a = pymatching.Matching.from_detector_error_model(dem).decode_batch(d)[:, 0].astype(int)
            shots = np.flatnonzero(a != h.fusion(q.graphlike(dem, h.STEP), d)).tolist() + shots
            assert len(shots) == x["in_sample"] + x["beyond_sample"]
        d = dets[shots]
        pm = pymatching.Matching.from_detector_error_model(dem).decode_batch(d)[:, 0].astype(int)
        h.STEP = FINE
        model = q.graphlike(dem, FINE)
        (ka, ma, ta), (kb, mb, tb) = h.certify(model, d, pm), h.certify(model, d, 1 - pm)
        h.STEP = "0.000001"
        assert ta == tb == len(shots)
        r["disputed_fine"] = [dict(shot=i, pymatching=str(a), other=str(b), proven_margin=float(m) if m > 0 else None)
                              for i, a, b, m in zip(shots, ka, kb, ma)]
        for v in r["disputed_fine"]:
            print(r["experiment"], r["prior"], v)
    else:
        r["disputed_fine"] = []
    Path(path).write_text(json.dumps(r, indent=1), encoding="utf-8", newline="\n")


if __name__ == "__main__":
    for f in sys.argv[2:]:
        main(sys.argv[1], f)
