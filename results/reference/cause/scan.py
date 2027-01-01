"""Correlated matching on real shots and on shots from the fitted model Q, for many experiments. See README.md in this folder.

    python scan.py EXPERIMENT_FOLDER OUTPUT_FOLDER     one experiment
    python scan.py table OUTPUT_FOLDER
"""
import json
import sys
from collections import defaultdict
from pathlib import Path

import numpy as np


def one(folder, out):
    import pymatching
    from google_run import load, two_folds
    from calibration import sample
    import stim
    e = Path(folder)
    r = "correlated_matching_decoder_with_rl_optimized_prior/error_model.dem"
    dem = stim.DetectorErrorModel.from_file(str(e / "decoding_results" / r))
    x = stim.read_shot_data_file(path=str(e / "detection_events.b8"), format="b8", num_detectors=dem.num_detectors).astype(np.uint8)
    y = stim.read_shot_data_file(path=str(e / "obs_flips_actual.b8"), format="b8", num_observables=1)[:, 0].astype(np.int8)
    dems = [d for d, _ in two_folds(x, dem)]
    mx, my = sample(dems, len(x), 10)
    gx, gy = sample([dem, dem], len(x), 30)
    bad = lambda x, y, dems: [int((pymatching.Matching.from_detector_error_model(d, enable_correlations=True).decode_batch(x[s::2], enable_correlations=True)[:, 0] != y[s::2]).sum()) for s, d in enumerate(dems)]
    res = dict(shots=len(x), events=[float(x.sum(1).mean()), float(mx.sum(1).mean()), float(gx.sum(1).mean())], flips=[int(y.sum()), int(my.sum()), int(gy.sum())],
               real=sum(bad(x, y, dems)), model=sum(bad(mx, my, dems)), real_google=sum(bad(x, y, [dem, dem])), model_google=sum(bad(gx, gy, [dem, dem])))
    name = "_".join((e.parts[-3], e.parts[-2], e.parts[-1]))
    (Path(out) / (name + ".json")).write_text(json.dumps(res))
    print(name, res, flush=True)


def table(out):
    g = defaultdict(list)
    for f in sorted(Path(out).glob("*.json")):
        d, _, *q, b, r = f.stem.split("_")
        g[d, int(r[1:])].append(json.loads(f.read_text()))
    a = lambda k, n: -np.log(1 - 2 * k / n)
    print("d rounds experiments | events real, Q, Google's rates | failure rate % real, Q | ratio of a real/Q [95 %] | with Google's rates: real, own samples, ratio | raw logical flips %: real, Q")
    slope = defaultdict(list)
    for (d, r), v in sorted(g.items()):
        n = sum(x["shots"] for x in v)
        s = {k: np.mean([a(x[k], x["shots"]) for x in v]) for k in ("real", "model", "real_google", "model_google")}
        err = {k: np.sqrt(np.sum([(2 / (1 - 2 * x[k] / x["shots"])) ** 2 * x[k] / x["shots"] * (1 - x[k] / x["shots"]) / x["shots"] for x in v])) / len(v) for k in s}
        q = s["real"] / s["model"]
        w = 1.96 * np.hypot(err["real"] / s["real"], err["model"] / s["model"])
        rate = lambda k: 100 * sum(x[k] for x in v) / n
        ev, fl = np.mean([x["events"] for x in v], 0), 100 * np.sum([x["flips"] for x in v], 0) / n
        print(f"{d} {r:4d} {len(v):3d} | {ev[0]:7.2f} {ev[1]:7.2f} {ev[2]:7.2f} | {rate('real'):6.3f} {rate('model'):6.3f} | {q:.2f} [{q * np.exp(-w):.2f}, {q * np.exp(w):.2f}] | {rate('real_google'):6.3f} {rate('model_google'):6.3f} {s['real_google'] / s['model_google']:.2f} | {fl[0]:.2f} {fl[1]:.2f}")
        slope[d].append((r, s["real"], err["real"], s["model"], err["model"]))
    for d, v in slope.items():
        v = np.array([x for x in v if x[0] >= 10])
        if len(v) < 2:
            continue
        fit = [np.polyfit(v[:, 0], v[:, i], 1, w=1 / v[:, i + 1]) for i in (1, 3)]
        print(f"{d}: from 10 rounds on, a = start + rounds * slope; real {fit[0][1]:.4f} + r * {fit[0][0]:.5f}, Q {fit[1][1]:.4f} + r * {fit[1][0]:.5f}; ratio of slopes {fit[0][0] / fit[1][0]:.2f}")


if __name__ == "__main__":
    table(sys.argv[2]) if sys.argv[1] == "table" else one(*sys.argv[1:])
