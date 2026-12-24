"""Audit published and current decoders on Google's 2024 surface-code data (105-qubit processor).

    python hardware2024.py DATA EXPERIMENT PRIOR SHOTS SCAN OUT.json

DATA is the unpacked archive google_105Q_surface_code_d3_d5_d7.zip (doi:10.5281/zenodo.13273331, CC BY 4.0), EXPERIMENT a
directory such as d7_at_q6_7/X/r30, PRIOR `si1000` or `rl_optimized`. The reference is the graphlike decomposition of the
published error model with that prior. The first SHOTS shots are certified for every decoder. The first SCAN shots are decoded with
the two tools that claim exactness, and every shot on which they disagree is certified too.

Decoders that claim a lightest fault of this matching model: PyMatching and Fusion Blossom, run here.
Decoders with another objective: correlated matching (PyMatching's, run here, and the published one), Harmony and Libra. For
them `wrong` measures the distance from plain matching. It is not a defect.
"""
import json
import sys
import tempfile
from importlib.metadata import version
from pathlib import Path

import fusion_blossom as fb
import numpy as np
import pymatching
import stim

import qectool as q

STEP = "0.000001"
CHUNK = 2500


def fusion(model, dets):
    """Fusion Blossom on the checker's integer weights; every boundary edge gets its own virtual vertex."""
    edges, obs, virtual, n = [], [], [], model.m
    for e in model.mechs:
        if len(e.dets) == 1:
            virtual.append(n); n += 1
        edges.append((e.dets[0], e.dets[1] if len(e.dets) == 2 else n - 1, e.weight)); obs.append(len(e.obs))
    solver = fb.SolverSerial(fb.SolverInitializer(n, edges, virtual))
    res = []
    for r in dets:
        solver.solve(fb.SyndromePattern(np.flatnonzero(r).tolist()))
        res.append(sum(obs[j] for j in solver.subgraph()) % 2)
        solver.clear()
    return np.array(res)


def certify(model, dets, pred):
    """Verdict kinds, margins for the unrounded weights, and the number of shots with tight bounds."""
    kinds, margins, tight = [], [], 0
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
        for i, v in enumerate(ver):
            own, other = w[i, p[i]], w[i, 1 - p[i]]
            tight += int(v[1]) == other == own if v[0] == "radius" else [int(v[1]), int(v[2])] == [other, own]
        kinds += [v[0] for v in ver]
        margins.append(q.real_margin(ver, STEP))
    return np.array(kinds), np.concatenate(margins), tight


def main(data, name, prior, shots, scan, out_file):
    e = Path(data) / name
    paths = {p.name: p for p in sorted((e / "decoding_results").glob(f"*_{prior}_prior"))}
    dems = {(p / "error_model.dem").read_bytes() for p in paths.values()}
    if len(dems) != 1:
        raise SystemExit("the published decoders do not share one error model")
    dem = stim.DetectorErrorModel(dems.pop().decode())
    model = q.graphlike(dem, STEP)
    read = lambda f, **k: stim.read_shot_data_file(path=str(f), format="b8", **k)[:int(scan)]
    dets = read(e / "detection_events.b8", num_detectors=dem.num_detectors)
    bit = lambda f: read(f, num_observables=1)[:, 0].astype(int)
    actual = bit(e / "obs_flips_actual.b8")
    n = min(int(shots), len(dets))
    first = {
        f"pymatching {version('pymatching')}": pymatching.Matching.from_detector_error_model(dem).decode_batch(dets)[:, 0].astype(int),
        f"fusion-blossom {version('fusion-blossom')}": fusion(model, dets),
    }
    a, b = first.values()
    rest = n + np.flatnonzero(a[n:] != b[n:])
    errors = {k: int((p != actual).sum()) for k, p in first.items()}
    disputed = dict(shots=len(dets), in_sample=int((a[:n] != b[:n]).sum()), beyond_sample=len(rest), logical_errors=errors)
    if len(rest):
        (ka, ma, ta), (kb, mb, tb) = (certify(model, dets[rest], p[rest]) for p in (a, b))
        disputed |= dict(tight=int(ta + tb), verdicts=[dict(shot=int(i), **{k: [str(x[j]), round(float(y[j]), 7) if y[j] > 0 else None] for k, x, y in zip(first, (ka, kb), (ma, mb))})
                                                  for j, i in enumerate(rest)])
    dets, actual = dets[:n], actual[:n]
    now = {k: p[:n] for k, p in first.items()}
    now[f"pymatching {version('pymatching')} correlated"] = pymatching.Matching.from_detector_error_model(
        dem, enable_correlations=True).decode_batch(dets, enable_correlations=True)[:, 0].astype(int)
    base = a[:n]
    pred = now | {"published " + k.split("_decoder")[0]: bit(p / "obs_flips_predicted.b8")[:n] for k, p in paths.items()}
    kind, margin, tight = certify(model, dets, base)
    split = np.flatnonzero(np.any([p != base for p in pred.values()], axis=0))    # shots that need the other prediction too
    kind2, margin2, tight2 = kind.copy(), margin.copy(), 0
    if len(split):
        kind2[split], margin2[split], tight2 = certify(model, dets[split], 1 - base[split])
    table = {}
    for k, p in pred.items():
        kd, mg = np.where(p == base, kind, kind2), np.where(p == base, margin, margin2)
        real = mg > 0
        wrong = (kd == "wrong") & real
        table[k] = dict(correct=int((kd == "correct").sum()), wrong=int((kd == "wrong").sum()), radius=int((kd == "radius").sum()),
                        correct_real=int(((kd == "correct") & real).sum()), wrong_real=int(wrong.sum()), open=int((~real).sum()),
                        logical_errors=int((p != actual).sum()), logical_errors_in_wrong=int((p != actual)[wrong].sum()),
                        wrong_margins_largest=sorted(np.round(mg[wrong], 6).tolist(), reverse=True)[:20])
    res = dict(experiment=name, prior=prior, step=STEP, shots=len(dets), detectors=model.m, mechanisms=len(model.mechs),
               parallel_edges=len(model.mechs) - len({m.dets for m in model.mechs}),
               fired_mean=round(float(dets.sum(axis=1).mean()), 2), certificates=len(dets) + len(split), tight=int(tight + tight2), exact_tools=disputed,
               decoders=table)
    Path(out_file).write_text(json.dumps(res, indent=1), encoding="utf-8", newline="\n")
    print(json.dumps(res), flush=True)


if __name__ == "__main__":
    main(*sys.argv[1:])
