"""Pilot on simulated rotated memory experiments with circuit-level noise.

    python pilot.py tight OUT.json D P SHOTS [--step S] [--rounds R] [--basis x|z]   tightness, verdicts, post-selection
    python pilot.py time  OUT.json D P SHOTS                                        cost per shot; run it alone

SHOTS counts shots with a non-empty syndrome. `tight` also reports the empty ones that were sampled on the way.
"""
import argparse
import csv
import json
import tempfile
import time
from pathlib import Path

import numpy as np
import pymatching

import qectool as q

CHUNK = 10000
GAPS = (0, 1, 2, 3, 4, 6)
SEED = 100


def tight(d, p, n, step, rounds, basis):
    c = q.memory(d, p, rounds, basis)
    model = q.graphlike(c, step)
    every, obs_every = q.sample_all(c, n, SEED)
    full = every.any(axis=1)
    dets, obs = every[full], obs_every[full, 0].astype(int)
    try:
        oracle = q.class_oracle(model)
    except ValueError:      # the observable would need a twist
        oracle = None
    kinds, gaps, real, preds, sizes = [], [], [], [], []
    n_tight = optimal = disagree = false = ties = 0
    for a in range(0, n, CHUNK):
        x = dets[a:a + CHUNK]
        with tempfile.TemporaryDirectory() as t:
            out = Path(t)
            fired, pred, wit = q.decode(model, x)
            q.write_inputs(out, model, fired, pred, wit)
            q.certify(out, "--faults", str(out / "faults.txt"))
            code, text, err = q.check(out)
            if code:
                raise SystemExit(f"checker exit {code}: {err or text[-300:]}")
            ver = q.verdicts(text)
            w = q.fault_weights(model, x, out / "faults.txt")   # explicit faults: upper bounds on both classes
            real.append(q.real_margin(ver, step))
        kind = np.array([v[0] for v in ver])
        pr, i = np.array([len(y) for y in pred]), np.arange(len(x))
        own, other = w[i, pr], w[i, 1 - pr]
        radius = np.array([int(v[1]) if v[0] != "wrong" else -1 for v in ver])
        sizes += [int(v[3]) for v in ver if v[0] == "correct"]
        n_tight += int((radius == other).sum())          # packing value = weight of an explicit fault
        optimal += sum(v[0] == "correct" and v[4] == "optimal" for v in ver)
        ties += int((own == other).sum())
        false += int(((kind == "correct") & (own >= other)).sum() + ((kind == "wrong") & (own <= other)).sum())
        if oracle:
            o = [oracle.decode_batch(np.c_[x, np.full(len(x), b, dtype=x.dtype)], return_weights=True)[1] for b in (0, 1)]
            disagree += int((np.rint(np.array(o)).astype(int).T != w).any(axis=1).sum())
        kinds.append(kind); preds.append(pr); gaps.append((other - own) / 2 * float(step))
    kind, gap, real = np.concatenate(kinds), np.concatenate(gaps), np.concatenate(real)
    bad = np.concatenate(preds) != obs
    keep = lambda g, m: dict(accepted=round(float(m.mean()), 5), errors=int(bad[m].sum()))
    return dict(d=d, p=p, rounds=rounds or d, basis=basis, step=step, shots=n, detectors=model.m, mechanisms=len(model.mechs),
                sampled=len(every), empty=int((~full).sum()), logical_errors_empty=int(obs_every[~full, 0].sum()),
                verdicts={k: int((kind == k).sum()) for k in np.unique(kind)}, tight=n_tight, witness_optimal=optimal, ties=ties,
                correct_after_rounding=int((real > 0).sum()), fault_size_mean=round(float(np.mean(sizes)), 2),
                fault_size_p99=int(np.percentile(sizes, 99)), false_verdicts=false, oracle_disagreements=disagree if oracle else None, logical_errors=int(bad.sum()),
                postselection=[dict(min_gap=g, integer=keep(g, (gap >= g) if g else (gap > 0)), real=keep(g, (real >= g) if g else (real > 0)))
                               for g in GAPS])


def summary(a):
    """Median with a 95 % bootstrap interval over shots, mean, and 95th and 99th percentile."""
    b = np.random.default_rng(0).choice(a, (1000, len(a)))
    r = lambda x: round(float(x), 2)
    return dict(median=r(np.median(a)), ci=[r(x) for x in np.percentile(np.median(b, axis=1), [2.5, 97.5])],
                mean=r(a.mean()), p95=r(np.percentile(a, 95)), p99=r(np.percentile(a, 99)))


def times(out):
    code, text, err = q.check(out, "--time")
    if code:
        raise SystemExit(f"checker exit {code}: {err or text[-300:]}")
    return q.verdicts(text)


def timing(d, p, n, step, copies=100, repeats=5):
    """Decoding, generation and checking on the same shots, in microseconds; per shot the median of the repeats.

    Decoding time of a shot is that of a batch of `copies` equal shots, divided by `copies`.
    """
    c = q.memory(d, p)
    model = q.graphlike(c, step)
    dets, _ = q.sample(c, n, SEED)
    g = pymatching.Matching()
    for e in model.mechs:
        kw = dict(fault_ids=set(e.obs), weight=e.weight, merge_strategy="smallest-weight")
        g.add_edge(*e.dets, **kw) if len(e.dets) == 2 else g.add_boundary_edge(e.dets[0], **kw)
    g.decode_batch(dets[:10])
    dec, gen, chk, core, tree, batch = [], [], [], [], [], []
    with tempfile.TemporaryDirectory() as t:
        out = Path(t)
        q.write_inputs(out, model, *q.decode(model, dets))
        for _ in range(repeats):
            row = []
            for x in dets:
                b = np.repeat(x[None], copies, axis=0)
                t0 = time.perf_counter(); g.decode_batch(b); row.append((time.perf_counter() - t0) / copies * 1e6)
            dec.append(row)
            t0 = time.perf_counter(); g.decode_batch(dets); batch.append((time.perf_counter() - t0) / n * 1e6)
            q.certify(out)
            rows = list(csv.DictReader((out / "stats.csv").open()))
            gen.append([int(r["gen_ns"]) / 1e3 for r in rows])
            v = times(out)
            chk.append([int(x[-1]) / 1e3 for x in v]); core.append([int(x[-2]) / 1e3 for x in v])
        cert = (out / "cert.txt").stat().st_size
        q.certify(out, "--tree")
        for _ in range(repeats):
            tree.append([int(x[-1]) / 1e3 for x in times(out)])
        cert_tree = (out / "cert.txt").stat().st_size
    kind = [x[0] for x in v]
    dec, gen, chk, core, tree = (np.median(np.array(a), axis=0) for a in (dec, gen, chk, core, tree))
    fired = np.array([int(r["fired"]) for r in rows])
    lo, hi = fired <= np.percentile(fired, 25), fired >= np.percentile(fired, 75)
    size = {k: np.array([int(r["bytes_" + k]) for r in rows]) for k in ("syndrome", "opposite")}
    return dict(d=d, p=p, step=step, shots=n, repeats=repeats, copies=copies, detectors=model.m, mechanisms=len(model.mechs),
                decode=summary(dec), generate=summary(gen), check=summary(chk), total=summary(dec + gen + chk),
                check_without_parsing=summary(core), check_tree_only=summary(tree), cert_bytes_mean_tree_only=round(cert_tree / n),
                verdicts={k: kind.count(k) for k in sorted(set(kind))},
                decode_batch_mean=round(float(np.median(batch)), 2), cert_bytes_mean=round(cert / n),
                bytes_few_vs_many_fired={k: [round(float(b[lo].mean())), round(float(b[hi].mean()))] for k, b in size.items()})


if __name__ == "__main__":
    a = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    a.add_argument("mode", choices=["tight", "time"]); a.add_argument("out"); a.add_argument("d", type=int)
    a.add_argument("p", type=float); a.add_argument("shots", type=int); a.add_argument("--step", default="0.1")
    a.add_argument("--rounds", type=int); a.add_argument("--basis", choices=["x", "z"], default="z")
    a = a.parse_args()
    r = tight(a.d, a.p, a.shots, a.step, a.rounds, a.basis) if a.mode == "tight" else timing(a.d, a.p, a.shots, a.step)
    Path(a.out).write_text(json.dumps(r, indent=1), encoding="utf-8", newline="\n")
    print(json.dumps(r))
