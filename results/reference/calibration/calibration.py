"""Predicted against counted failures of our decoder on real and on model shots of one d=5 experiment. See README.md in this folder.

    python calibration.py EXPERIMENT_FOLDER BEAM PROCESSES SAVED_RUN.npz MEMORY_RUN.npz OUTPUT.npz

Needs google_run.py, fast.py, and refit_parity.py under the name refit.py, from decoder-switch-trial.
risk = mass share of the class not chosen (nan where not computed), weight = 1 or 1 / FIFTH.
"""
import sys
import tempfile
from multiprocessing import Pool
from multiprocessing.pool import ThreadPool
from pathlib import Path

import numpy as np

from google_run import Fast, beam, load, model_text, two_folds

SETTINGS, SHARE, FIFTH = ("1000", "1e-6", "0.2"), 0.15, 0.2


def masses(x, dems, program, processes, chosen, settings=SETTINGS):
    """Masses of the chosen shots; shots of parity s use model s."""
    z, jobs = np.full((len(x), 2), np.nan), []
    with tempfile.TemporaryDirectory() as folder, ThreadPool(processes) as pool:
        for s, dem in enumerate(dems):
            model = Path(folder) / f"model{s}"
            model.write_text(model_text(dem))
            i = chosen[chosen % 2 == s]
            jobs += [(j, [program, str(model), *settings]) for j in np.array_split(i, max(1, len(i) // 250))]
        for (j, _), r in zip(jobs, pool.imap(beam, [([np.flatnonzero(x[k]) for k in j], c) for j, c in jobs])):
            z[j] = r
    return z


def sample(dems, shots, seed):
    """As in memory_check.py."""
    x, y = None, np.zeros(shots, np.int8)
    for s, d in enumerate(dems):
        a, b, _ = d.compile_sampler(seed=seed + s).sample(shots // 2)
        x = np.zeros((shots, a.shape[1]), np.uint8) if x is None else x
        x[s::2], y[s::2] = a, b[:, 0]
    return x, y


def cheap(job):
    return DECODERS[job[0]](X[job[1]])


def matching(x, dems, processes):
    global DECODERS, X
    DECODERS, X = [Fast(d) for d in dems], x
    co, signal = np.zeros(len(x), np.int8), np.zeros(len(x))
    jobs = [(s, i) for s in (0, 1) for i in np.array_split(np.arange(s, len(x), 2), 16)]
    with Pool(processes) as pool:
        for (_, i), f in zip(jobs, pool.map(cheap, jobs, chunksize=1)):
            away = 1 - 2 * f["co"].astype(float)
            co[i], signal[i] = f["co"], np.minimum(away * f["gap_mw"], away * f["gap_co"])
    return co, signal


def judge(co, z, sent):
    """Decision (beam where sent, else matching) and the mass share of the other class."""
    pred = np.where(sent, z[:, 1] > z[:, 0], co).astype(np.int8)
    return pred, z[np.arange(len(z)), 1 - pred] / z.sum(1)


if __name__ == "__main__":
    folder, program, processes, saved, memory, output = Path(sys.argv[1]), sys.argv[2], int(sys.argv[3]), *map(np.load, sys.argv[4:6]), sys.argv[6]
    x, actual, _, [(dem, _)] = load(folder)
    x, n, rng = x.astype(np.uint8), len(x), np.random.default_rng(7)
    assert np.array_equal(saved["actual"], actual), "not the same shots"
    dems, out = [d for d, _ in two_folds(x, dem)], {}
    mx, my = sample(dems, n, 10)
    other = int((mx.sum(1) != memory["model_events"]).sum())    # the fit can end at slightly different rates on another machine
    print(folder.parts[-3:], "model shots with another event count than in memory_check:", other, flush=True)
    co, signal = matching(mx, dems, processes)
    msent = np.zeros(n, bool)
    msent[np.argsort(signal, kind="stable")[:round(SHARE * n)]] = True
    for name, x, t, co, sent, z in (("real", x, actual, saved["co"], ~np.isnan(saved["z"][:, 0]), saved["z"]), ("model", mx, my, co, msent, None)):
        rest = np.flatnonzero(~sent)
        rest = np.sort(rng.choice(rest, round(FIFTH * len(rest)), replace=False))
        new = masses(x, dems, program, processes, rest if z is not None else np.sort(np.r_[rest, np.flatnonzero(sent)]))
        z = np.where(sent[:, None], z, new) if z is not None else new
        pred, risk = judge(co, z, sent)
        bad = pred != t
        assert other and name == "model" or np.array_equal(bad, memory[name + "_bad"]), "other decisions than in memory_check"
        weight = np.where(sent, 1.0, (~sent).sum() / len(rest))
        out |= {name + "_bad": bad, name + "_risk": risk, name + "_weight": weight, name + "_sent": sent, name + "_z": z, name + "_class": pred}
        k = ~np.isnan(risk)
        print(folder.parts[-3:], name, "failures", int(bad.sum()), "in memory_check", int(memory[name + "_bad"].sum()), "predicted", round(float((risk * weight)[k].sum()), 1), flush=True)
    np.savez_compressed(output, **out)
