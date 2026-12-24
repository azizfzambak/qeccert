"""Command-line front end.

    python cli.py simulate -d 5 -p 0.001 -n 1000 [--break 0.05] [--out DIR]
    python cli.py audit --circuit C.stim --dets DETS.01 --pred PRED.01 [--min-gap 3] [--out DIR]

`simulate` samples a rotated surface-code memory experiment, decodes it with PyMatching, certifies every
shot and checks it with the verified checker. `--break` flips that fraction of the predictions, as a buggy
decoder would. `audit` does the same for your own circuit, detection events and predictions, given as
text files with one line of 0/1 characters per shot.
"""
import argparse
import tempfile
from collections import Counter
from pathlib import Path

import numpy as np
import stim

import qectool as q


def read01(path, width):
    a = np.array([[int(c) for c in l] for l in Path(path).read_text(encoding="utf-8").split()], dtype=np.uint8)
    if a.ndim != 2 or a.shape[1] != width or a.max(initial=0) > 1:
        raise SystemExit(f"{path}: expected lines of {width} characters 0/1")
    return a


def report(out, step, min_gap, truth=None, broken=None):
    code, text, err = q.check(out)
    if code == 2:
        raise SystemExit(err)
    v = q.verdicts(text)
    kind = Counter(x[0] for x in v)
    print(f"shots {len(v)}")
    for k, name in [("correct", "reported class proven to hold every lightest fault"),
                    ("wrong", "reported class proven NOT to hold a lightest fault"),
                    ("radius", "undecided (radius only)"), ("rejected", "invalid certificate")]:
        print(f"  {k:9}{kind[k]:8}   {name}")
    # Real.lean: the gap for the real weights loses one rounding step per mechanism in the witness
    gap = np.where([x[0] == "correct" for x in v], q.real_margin(v, step), -np.inf)
    ok = gap >= min_gap if min_gap > 0 else gap > 0
    print(f"accepted, certified log-likelihood gap {'>= %g' % min_gap if min_gap > 0 else '> 0'} "
          f"(rounding deducted): {ok.sum()} ({ok.mean():.2%})")
    if truth is not None:
        print(f"  logical errors: {truth.sum()} of {len(v)} overall, {truth[ok].sum()} of {ok.sum()} accepted")
    if broken is not None:
        w = np.array([x[0] == "wrong" for x in v])
        print(f"  predictions flipped on purpose: {broken.sum()}, of which proven wrong: {(w & broken).sum()}; "
              f"unflipped but proven wrong: {(w & ~broken).sum()}")
    print(f"files: {out}")
    return 1 if kind["rejected"] else 0


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    s, a = sub.add_parser("simulate"), sub.add_parser("audit")
    s.add_argument("-d", type=int, default=3); s.add_argument("-p", type=float, default=0.001)
    s.add_argument("-n", type=int, default=1000); s.add_argument("--seed", type=int, default=0)
    s.add_argument("--break", dest="brk", type=float, default=0.0)
    a.add_argument("--circuit", required=True); a.add_argument("--dets", required=True)
    a.add_argument("--pred", required=True)
    for x in (s, a):
        x.add_argument("--out"); x.add_argument("--step", default="0.1", help="rounding step of the weights")
        x.add_argument("--min-gap", type=float, default=0.0, help="acceptance threshold, natural log units")
    o = ap.parse_args()
    out = Path(o.out or tempfile.mkdtemp(prefix="qeccert-"))
    truth = broken = None
    if o.cmd == "simulate":
        c = q.memory(o.d, o.p)
        model = q.graphlike(c, o.step)
        dets, obs = q.sample(c, o.n, o.seed)
        fired, pred, wit = q.decode(model, dets)
        if o.brk:
            broken = np.random.default_rng(o.seed).random(o.n) < o.brk
            pred = [([] if p else [0]) if b else p for p, b in zip(pred, broken)]
        truth = np.array([len(p) for p in pred]) != obs[:, 0]
        if broken is None:
            q.write_inputs(out, model, fired, pred, wit)
        else:  # the witness belongs to the unflipped answer; let the certifier supply one
            q.write_inputs(out, model, fired, pred, None)
    else:
        c = stim.Circuit.from_file(o.circuit)
        model = q.graphlike(c, o.step)
        if model.k != 1:
            raise SystemExit("this version certifies circuits with exactly one observable")
        dets, pr = read01(o.dets, model.m), read01(o.pred, 1)
        if len(dets) != len(pr):
            raise SystemExit("different numbers of shots and predictions")
        q.write_inputs(out, model, [np.flatnonzero(r).tolist() for r in dets], [[0] if r[0] else [] for r in pr], None)
    q.certify(out)
    raise SystemExit(report(out, o.step, o.min_gap, truth, broken))


if __name__ == "__main__":
    main()
