"""Recheck, from the text of the model files, the shots on which the simplex decoder misses the lightest class.

    python colour_recheck.py OUT.json DATA EXPERIMENT/PRIOR:SHOTS...

DATA is the dataset directory of doi:10.5281/zenodo.14238944. SHOTS is a number n for the first n
shots, or a list of shot numbers with commas. Example: d3_east/X/r07/si1000:346,362. For every such shot the lighter fault is
written down with its mechanisms, and its syndrome, class and weight are recomputed from a second, separate reading of the model file.
"""
import json
import math
import re
import sys
from pathlib import Path

import numpy as np
import stim

import hyper
import hyper_audit as audit


def read(path):
    """Mechanism (set of targets) -> probabilities, without Stim."""
    out = {}
    for line in path.read_text(encoding="utf-8").splitlines():
        m = re.fullmatch(r"error\(([^)]*)\)(.*)", line.strip())
        if m:
            t = set()
            for x in m[2].split():
                if x != "^":
                    t ^= {x}
            out.setdefault(frozenset(t), []).append(float(m[1]))
    return out


def recheck(data, name):
    name, which = name.split(":")
    *exp, prior = name.split("/")
    which = [int(x) for x in which.split(",") if x] if "," in which else list(range(int(which)))
    here = Path(data, *exp)
    pub = here / "decoding_results" / f"simplex_decoder_with_{prior}_prior"
    model = hyper.hypergraph(stim.DetectorErrorModel.from_file(pub / "error_model.dem"), audit.STEP)
    load = lambda f, **k: stim.read_shot_data_file(path=str(f), format="b8", **k)[which]
    dets = load(here / "detection_events.b8", num_detectors=model.m)
    pred = load(pub / "obs_flips_predicted.b8", num_observables=1)[:, 0].astype(int)
    text = read(pub / "error_model.dem")
    unit, rows = float(audit.STEP) / 2, []
    for i, sol in enumerate(audit.bounds(model, dets)):
        weight = [s[3] if s[3] is not None else math.inf for s in sol]
        best = int(np.argmin(weight))
        if pred[i] == best or sol[1 - best][1] <= weight[best]:
            continue
        s, w, fault = set(), 0.0, []
        for j in np.flatnonzero(sol[best][2]):
            e = model.mechs[j]
            t = frozenset([f"D{x}" for x in e.dets] + [f"L{x}" for x in e.obs])
            p, = text[t]
            s ^= t
            w += math.log((1 - p) / p)
            fault.append(sorted(t))
        want = {f"D{x}" for x in np.flatnonzero(dets[i])} | ({"L0"} if best else set())
        rows.append(dict(shot=which[i], predicted=int(pred[i]), lightest_class=best, weight=round(w, 6), other_class_at_least=round(sol[1 - best][1] * unit, 6),
                         lighter_fault=fault, agrees_with_text=s == want and abs(w - weight[best] * unit) < 1e-4))
    return dict(experiment="/".join(exp), prior=prior, shots_searched=len(which), same_detectors_twice=len(text) - len({frozenset(x for x in t if x[0] == "D") for t in text}), shots=rows)


if __name__ == "__main__":
    out, data, *names = sys.argv[1:]
    Path(out).write_text(json.dumps([recheck(data, n) for n in names], indent=1), encoding="utf-8", newline="\n")
