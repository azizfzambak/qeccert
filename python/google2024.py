"""Certify every decoder's prediction on Google's 2024 surface-code data with one certificate per shot.

    python google2024.py DATA EXPERIMENT PRIOR SHOTS OUT.json

DATA, EXPERIMENT and PRIOR as in hardware2024.py. The certificate shows, with packings from PyMatching's own duals (pm_duals.py),
that every lightest fault for the unrounded weights lies in one class. With one observable this decides all predictions at once:
the predictions of that class are correct, the others wrong. Shots without a positive margin for the unrounded weights are `open`.
Post-selection on the certified margin is reported for thresholds fixed in advance, with simultaneous exact 95 % intervals.
"""
import json
import sys
import time
from importlib.metadata import version
from pathlib import Path

import numpy as np
import pymatching
import stim

import postselect
import qectool as q


def main(data, name, prior, shots, out_file):
    e, t0 = Path(data) / name, time.time()
    paths = {p.name: p for p in sorted((e / "decoding_results").glob(f"*_{prior}_prior"))}
    dems = {(p / "error_model.dem").read_bytes() for p in paths.values()}
    if len(dems) != 1:
        raise SystemExit("the published decoders do not share one error model")
    dem = stim.DetectorErrorModel(dems.pop().decode())
    model = q.graphlike(dem, postselect.STEP)
    read = lambda f, **k: stim.read_shot_data_file(path=str(f), format="b8", **k)[:int(shots)]
    dets = read(e / "detection_events.b8", num_detectors=dem.num_detectors)
    bit = lambda f: read(f, num_observables=1)[:, 0].astype(int)
    actual = bit(e / "obs_flips_actual.b8")
    lightest, margin, exact = postselect.margins(model, dets)
    M, v = pymatching.Matching.from_detector_error_model, version("pymatching")
    pred = {f"pymatching {v}": M(dem).decode_batch(dets), f"pymatching {v} correlated": M(dem, enable_correlations=True).decode_batch(dets, enable_correlations=True)}
    pred = {k: p[:, 0].astype(int) for k, p in pred.items()} | {"published " + k.split("_decoder")[0]: bit(p / "obs_flips_predicted.b8") for k, p in paths.items()}
    real, table = margin > 0, {}
    for k, p in pred.items():
        bad, wrong = p != actual, (p != lightest) & real
        table[k] = dict(correct=int(((p == lightest) & real).sum()), wrong=int(wrong.sum()), open=int((~real).sum()), logical_errors=int(bad.sum()),
                        logical_errors_in_wrong=int(bad[wrong].sum()), largest_wrong_margin=round(float(margin[wrong].max()), 4) if wrong.any() else None)
    res = dict(experiment=name, prior=prior, step=postselect.STEP, shots=len(dets), detectors=model.m, mechanisms=len(model.mechs),
               fired_mean=round(float(dets.sum(axis=1).mean()), 2), bound_exact=exact, seconds=round(time.time() - t0), decoders=table,
               postselection=postselect.table(margin, lightest != actual))
    Path(out_file).write_text(json.dumps(res, indent=1), encoding="utf-8", newline="\n")
    print(json.dumps(res), flush=True)


if __name__ == "__main__":
    main(*sys.argv[1:])
