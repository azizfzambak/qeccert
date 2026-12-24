"""The shots that span.py leaves open: difference of the lightest class weights at every generating model, and whether a tie at the second
prior is there before rounding too: the difference in log-odds of the two faults found, from the error rates as printed in the file. The
printed rates of mechanisms that are equal by symmetry can differ in the 16th digit.

    python theory/open_shots.py DATA        DATA holds the folders X/r10 ... of patch d7_at_q6_7
"""
import json
import sys
from decimal import Decimal
from pathlib import Path

import numpy as np
import stim

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "python"))
import pm_duals  # noqa: E402
import qectool as q  # noqa: E402
import span  # noqa: E402

for f in sorted((ROOT / "results/regions/sets").glob("*.json")):
    shots = [i for i, c in enumerate(json.loads(f.read_text(encoding="utf-8"))["by_shot"]) if c == "u"]
    if not shots:
        continue
    b, r, how = f.stem.split("_")
    E = Path(sys.argv[1]) / b / r
    A, B = (stim.DetectorErrorModel.from_file(E / f"decoding_results/correlated_matching_decoder_with_{p}_prior/error_model.dem") for p in ("rl_optimized", "si1000"))
    dets = stim.read_shot_data_file(path=E / "detection_events.b8", format="b8", num_detectors=A.num_detectors)[shots].astype(np.uint8)
    first, second, _ = span.ends(A, B)
    gaps = [(W[:, 0] - W[:, 1]).tolist() for W in (pm_duals.both(m, dets)[0] for m in span.generators(first, second, span.groups(A, first, how)))]
    odds = [((1 - p) / p).ln() for p in q.probabilities(B)[2].values()]
    faults = pm_duals.both(second, dets)[1]
    real = [sum((odds[j] for j in np.flatnonzero(faults[0][i])), Decimal(0)) - sum((odds[j] for j in np.flatnonzero(faults[1][i])), Decimal(0)) for i in range(len(shots))]
    print(f.stem, "shots", shots, "differences", gaps, "unrounded at the second prior", [f"{x:.1e}" for x in real])
