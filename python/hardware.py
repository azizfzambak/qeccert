"""Audit the decoder predictions that were published with Google's 2022 surface-code data.

    python hardware.py DATA EXPERIMENT DECODER OUT.json

DATA is the unpacked archive google_qec3v5_experiment_data.zip (doi:10.5281/zenodo.6804040, CC BY 4.0),
EXPERIMENT one of its directories and DECODER `pymatching` or `correlated_matching`. The reference model is
circuit_detector_error_model.dem, the file with which both decoders were configured.
"""
import json
import sys
import tempfile
from pathlib import Path

import numpy as np
import pymatching
import stim

import qectool as q

STEP = "0.001"
CHUNK = 5000


def main(data, name, decoder, out_file):
    e = Path(data) / name
    dem = stim.DetectorErrorModel.from_file(str(e / "circuit_detector_error_model.dem"))
    model = q.graphlike(dem, STEP)
    dets = stim.read_shot_data_file(path=str(e / "detection_events.b8"), format="b8", num_detectors=dem.num_detectors)
    bits = lambda f: (np.frombuffer((e / f).read_bytes().replace(b"\n", b""), dtype=np.uint8) - 48).astype(int)
    pred, actual = bits(f"obs_flips_predicted_by_{decoder}.01"), bits("obs_flips_actual.01")
    now = pymatching.Matching.from_detector_error_model(dem).decode_batch(dets)[:, 0].astype(int)
    if not len(dets) == len(pred) == len(actual):
        raise SystemExit("files of different length")
    kinds, margins, tight, gen, chk, size = [], [], 0, [], [], 0
    for a in range(0, len(dets), CHUNK):
        d, p = dets[a:a + CHUNK], pred[a:a + CHUNK]
        with tempfile.TemporaryDirectory() as t:
            out = Path(t)
            q.write_inputs(out, model, [np.flatnonzero(r).tolist() for r in d], [[0] * int(x) for x in p], None)
            q.certify(out, "--faults", str(out / "faults.txt"))
            code, text, err = q.check(out)
            if code:
                raise SystemExit(f"checker exit {code}: {err or text[-300:]}")
            ver = q.verdicts(text)
            w = q.fault_weights(model, d, out / "faults.txt")
            margins.append(q.real_margin(ver, STEP))
            size += (out / "cert.txt").stat().st_size
        for i, v in enumerate(ver):
            own, other = w[i, p[i]], w[i, 1 - p[i]]
            tight += {"correct": lambda: [int(v[1]), int(v[2])] == [other, own], "wrong": lambda: [int(v[1]), int(v[2])] == [other, own],
                      "radius": lambda: int(v[1]) == other == own}[v[0]]()
        kinds += [v[0] for v in ver]
    kind, margin = np.array(kinds), np.concatenate(margins)
    real = margin > 0
    bad = pred != actual
    wrong = (kind == "wrong") & real
    res = dict(experiment=name, decoder=decoder, step=STEP, shots=len(dets), detectors=model.m, mechanisms=len(model.mechs),
               fired_mean=round(float(dets.sum(axis=1).mean()), 2), empty=int((~dets.any(axis=1)).sum()),
               verdicts={k: int((kind == k).sum()) for k in np.unique(kind)},
               verdicts_real={"correct": int(((kind == "correct") & real).sum()), "wrong": int(wrong.sum()),
                              "undecided": int((~real).sum())},
               tight=int(tight), cert_bytes_mean=round(size / len(dets)),
               differs_from_pymatching_2_4_0=int((pred != now).sum()),
               wrong_and_differs=int((wrong & (pred != now)).sum()),
               logical_errors=int(bad.sum()), logical_errors_pymatching_2_4_0=int((now != actual).sum()),
               logical_errors_in_wrong=int((bad & wrong).sum()),
               wrong_margin_median=round(float(np.median(margin[wrong])), 3) if wrong.any() else None,
               wrong_margin_max=round(float(margin[wrong].max()), 3) if wrong.any() else None)
    Path(out_file).write_text(json.dumps(res, indent=1), encoding="utf-8", newline="\n")
    print(json.dumps(res), flush=True)


if __name__ == "__main__":
    main(*sys.argv[1:])
