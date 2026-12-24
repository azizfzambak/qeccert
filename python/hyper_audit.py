"""Audit decoders on the colour-code data of the Willow processor, a model with mechanisms of up to six detectors.

    python hyper_audit.py EXPERIMENT PRIOR SHOTS OUT.json

EXPERIMENT is a directory of google_superdense_color_code_d3_d5.zip (doi:10.5281/zenodo.14238944), PRIOR the name of
a directory in its decoding_results; that directory's error model is the reference. For the first SHOTS shots, both classes are bounded
from below by packings and from above by explicit faults, `qeccheck` judges both possible predictions, and all published predictions
are counted against the result.
"""
import json
import sys
import tempfile
import time
from pathlib import Path

import numpy as np
import stim

import hyper
import qectool as q

STEP = "0.000001"


def bounds(model, dets, seconds=10.0, short=2.0, long=60.0):
    """For every shot and class: packing, its value, fault, its weight.

    Integer programming is needed only where the linear program does not end in a fault: up to `long` seconds as long as that class
    could contain the lightest fault, else `short` seconds, which only sharpen the upper end of the gap interval."""
    A, w = hyper.matrix(model)
    res = []
    for r in dets:
        b = [np.r_[r, c].astype(np.uint8) for c in (0, 1)]
        s = [hyper.solve(A, w, x, seconds=seconds, limit=0) for x in b]
        for c in sorted((0, 1), key=lambda c: s[c][1]):         # the class with the lower bound first
            if s[c][2] is None:
                other = s[1 - c][3]
                hopeless = other is not None and s[c][1] > other
                s[c] = (*s[c][:2], *hyper.lightest(A, w, b[c], s[c][4], s[c][1], short if hopeless else long), s[c][4])
        res.append([x[:4] for x in s])
    return res


def run_checker(model, fired, preds, certs):
    """Verdicts and seconds; `certs` has the lines of every shot."""
    with tempfile.TemporaryDirectory() as t:
        out = Path(t)
        q.write_inputs(out, model, fired, preds, None)
        lines = ["qeccert 1", f"dem {q.sha(out / 'model.dem')}", f"shots {q.sha(out / 'shots.txt')}"]
        for i, c in enumerate(certs):
            lines += [f"shot {i}", *c]
        (out / "cert.txt").write_text("\n".join([*lines, "end", ""]), encoding="utf-8", newline="\n")
        t0 = time.time()
        code, text, err = q.check(out)
        if code:
            raise SystemExit(f"checker exit {code}: {err or text[-300:]}")
        return q.verdicts(text), time.time() - t0


def judge(model, dets, sol):
    """Verdicts of the checker for the predictions 0 and 1 of every shot; array of shape (shots, 2) and the margins."""
    certs = []
    for s in sol:
        for c in (0, 1):
            (own, _, e, _), (other, _, f, _) = s[c], s[1 - c]
            certs.append(["o " + hyper.packing_text(other), "a " + hyper.packing_text(own)]
                         + (["w " + hyper.fault_text(e)] if e is not None else []) + (["c " + hyper.fault_text(f)] if f is not None else []))
    fired = [np.flatnonzero(r).tolist() for r in dets for _ in (0, 1)]
    v, sec = run_checker(model, fired, [[0] * c for _ in dets for c in (0, 1)], certs)
    return np.array([x[0] for x in v]).reshape(-1, 2), q.real_margin(v, STEP).reshape(-1, 2), sec


def main(experiment, prior, shots, out_file):
    e, n = Path(experiment), int(shots)
    dem = stim.DetectorErrorModel.from_file(str(e / "decoding_results" / prior / "error_model.dem"))
    model = hyper.hypergraph(dem, STEP)
    read = lambda f, **k: stim.read_shot_data_file(path=str(f), format="b8", **k)[:n]
    dets = read(e / "detection_events.b8", num_detectors=model.m)
    bit = lambda f: read(f, num_observables=1)[:, 0].astype(int)
    actual = bit(e / "obs_flips_actual.b8")
    t0 = time.process_time()
    sol = bounds(model, dets)
    used = time.process_time() - t0
    kind, margin, checked = judge(model, dets, sol)
    unit = float(STEP) / 2
    L = np.array([[s[c][1] for c in (0, 1)] for s in sol]) * unit
    U = np.array([[s[c][3] if s[c][3] is not None else np.inf for c in (0, 1)] for s in sol]) * unit
    best, row = U.argmin(1), np.arange(len(dets))
    low = np.maximum(L[row, 1 - best] - U[row, best], 0)
    high = U[row, 1 - best] - np.minimum(L[row, best], U[row, best])
    proven = (kind[row, best] == "correct") & (margin[row, best] > 0)
    if (proven & (kind[row, 1 - best] != "wrong")).any():
        raise SystemExit("the two predictions of a shot are not judged consistently")
    table = {}
    for p in sorted((e / "decoding_results").iterdir()):
        d = bit(p / "obs_flips_predicted.b8")
        wrong = proven & (d != best)
        table[p.name] = dict(correct=int((proven & (d == best)).sum()), wrong=int(wrong.sum()), logical_errors=int((d != actual).sum()),
                             logical_errors_in_wrong=int((d != actual)[wrong].sum()),
                             gap_at_least_in_wrong=np.sort(low[wrong])[::-1].round(3).tolist()[:30])
    res = dict(experiment="/".join(e.parts[-4:]), prior=prior, step=STEP, shots=len(dets), detectors=model.m, mechanisms=len(model.mechs),
               largest_mechanism=max(len(m.dets) for m in model.mechs), fired_mean=round(float(dets.sum(1).mean()), 2),
               proven=int(proven.sum()), bounds_exact=int((U - L < 1e-3).sum()), bounds_total=2 * len(dets),
               gap_exact=int((high - low < 2e-3).sum()), gap_interval_width_max=round(float((high - low).max()), 4),
               lightest_class_errors=int((best != actual).sum()), open_shots=[[int(i), round(float(low[i]), 4), round(float(high[i]), 4)] for i in np.flatnonzero(~proven)],
               cpu_seconds_per_shot=round(used / len(dets), 3), check_seconds_per_shot=round(checked / len(dets), 4), decoders=table)
    Path(out_file).write_text(json.dumps(res, indent=1), encoding="utf-8", newline="\n")
    print(json.dumps(res), flush=True)


if __name__ == "__main__":
    main(*sys.argv[1:])
