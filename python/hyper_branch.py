"""Branch certificates for models with hyperedges: colour-code data of the Willow processor, boxes around one error model.

    python hyper_branch.py EXPERIMENT PRIOR SHOTS EPS NODES OUT.json

EXPERIMENT and PRIOR as in hyper_audit.py. Every weight may change by a factor between 1 - EPS and 1 + EPS. The prediction tested is the class of
the lightest fault. Packings come from linear programming, which can stop below the lightest fault, so a leaf may fail for two reasons:
the witness is not good enough, or the packing is not. In the second case the tree branches on a mechanism that the linear program uses
only in part. Only the Lean checker's verdicts count; `refuted` also asks for an accepted certificate, `fails` means that integer programming
found a refuting fault but the packing for the refutation has a gap.
"""
import json
import os
import sys
import tempfile
import time
from collections import Counter
from concurrent.futures import ProcessPoolExecutor, as_completed
from pathlib import Path

import numpy as np
import stim

import hyper
import qectool as q
import robust
from branch import refuted_unrounded, spread


class Search:
    def __init__(self, lo, hi, syndrome, pred, nodes):
        self.A, self.l = hyper.matrix(lo)
        self.h = hyper.matrix(hi)[1]
        self.own = np.r_[syndrome, pred].astype(np.uint8)
        self.other = np.r_[syndrome, 1 - pred].astype(np.uint8)
        self.pool, self.limit, self.nodes, self.leaves, self.gap = [], nodes, 0, 0, None
        self.lines, self.counter = [], None

    def best_inside(self, F):
        """The witness that does best against F, or against nothing in particular if F is None: a lightest one at that corner."""
        c = (self.l + self.h) // 2 if F is None else np.where(F, self.l, self.h)
        _, _, e, _, _ = hyper.solve(self.A, c, self.own)
        if e is not None and not any((e == p).all() for p in self.pool):
            self.pool.append(e)
        return e

    def value(self, F, W):
        return int(self.l[(F == 1) & (W == 0)].sum() - self.h[(W == 1) & (F == 0)].sum())

    def go(self, used, unused):
        self.nodes += 1
        if self.nodes > self.limit:
            return False
        free = np.ones(len(self.l), dtype=bool)
        free[used + unused] = False
        b = (self.other + self.A[:, used].sum(1)) % 2
        b = b.astype(np.uint8)
        R, c, U = hyper.eliminate(self.A[:, free], b)
        dead = np.flatnonzero((c == 1) & ~R.any(axis=1))
        if len(dead):               # no fault is left here
            W = self.pool[-1]
            self.close(W, [(int(self.h.sum()), np.flatnonzero(U[dead[0]]).tolist())], int(self.h.sum()), used)
            return True
        seen = []
        while True:
            W = max(reversed(self.pool), key=lambda p: min((self.value(F, p) for F in seen), default=0))
            if seen and min(self.value(F, W) for F in seen) <= 0:
                break               # no single witness for the faults met here: branch where they differ
            corner = np.where(W, self.h, self.l)
            need = int(self.h @ W) - int(corner[used].sum())
            items, bound, f, _, _ = hyper.solve(self.A[:, free], corner[free], b, target=need)
            if bound > need:
                self.close(W, items, bound, used)
                return True
            if f is None:
                return False
            F = np.zeros(len(self.l), dtype=np.int64)
            F[free] = f
            F[used] = 1
            seen.append(F)
            if self.value(F, W) > 0:
                break               # the witness is good, the packing is not
            I = self.best_inside(F)
            if I is None:
                return False
            if self.value(F, I) <= 0:
                self.counter = F
                return False
        # Branch on a mechanism on which the faults met here differ, else on one of the last fault with the widest effect on the bound.
        count = np.sum(seen, axis=0)
        score = np.minimum(count, len(seen) - count) * (self.h - self.l + 1) * free
        if not score.any():
            score = seen[-1] * (self.l + 1) * free
        if not score.any():
            return False
        j = int(score.argmax())
        if not self.go(used + [j], unused) or not self.go(used, unused + [j]):
            return False
        self.lines.append(f"b {j}")
        return True

    def close(self, W, items, bound, used):
        corner = np.where(W, self.h, self.l)
        gap = bound + int(corner[used].sum()) - int(self.h @ W)
        self.gap = gap if self.gap is None else min(self.gap, gap)
        self.leaves += 1
        self.lines += ["w " + hyper.fault_text(W), "o " + hyper.packing_text(items)]

    def run(self):
        """Lines of a certificate, and what the search believes."""
        if self.best_inside(None) is None:
            return [], "open"
        if self.go([], []):
            return [f"branch {self.gap}", *self.lines], "holds"
        if self.counter is None:
            return [], "open"
        F = self.counter
        items, *_ = hyper.solve(self.A, np.where(F, self.l, self.h), self.own, fault=False)
        return ["c " + hyper.fault_text(F), "a " + hyper.packing_text(items)], "fails"


def one(job):
    """Prediction, certificate lines, belief, number of leaves and milliseconds for one shot."""
    A, w, lo, hi, r, nodes = job
    t0 = time.time()
    weight = [hyper.solve(A, w, np.r_[r, c].astype(np.uint8))[3] for c in (0, 1)]
    pred = int(np.argmin([np.inf if x is None else x for x in weight]))
    s = Search(lo, hi, r, pred, nodes)
    lines, b = s.run()
    return pred, lines, b, s.leaves if b == "holds" else 0, 1000 * (time.time() - t0)


def main(experiment, prior, shots, eps, nodes, out_file):
    E = Path(experiment)
    dem = stim.DetectorErrorModel.from_file(E / "decoding_results" / prior / "error_model.dem")
    model = hyper.hypergraph(dem, robust.STEP)
    dets = stim.read_shot_data_file(path=E / "detection_events.b8", format="b8", num_detectors=model.m)[:int(shots)].astype(np.uint8)
    lo, hi = robust.around(model, float(eps))
    A, w = hyper.matrix(model)
    rows = [None] * len(dets)
    with ProcessPoolExecutor(int(os.environ.get("JOBS", "1"))) as pool:
        jobs = {pool.submit(one, (A, w, lo, hi, r, int(nodes))): i for i, r in enumerate(dets)}
        for done, job in enumerate(as_completed(jobs), 1):      # one line per shot, so that a run that is stopped shows how far it came
            x = rows[jobs[job]] = job.result()
            print(out_file, "shot", jobs[job], x[2], "leaves", x[3], round(x[4]), "ms,", done, "done", file=sys.stderr, flush=True)
    preds, certs, belief, leaves, made = zip(*rows)
    with tempfile.TemporaryDirectory() as t:
        out = Path(t)
        q.write_inputs(out, lo, [np.flatnonzero(r).tolist() for r in dets], [[0] * p for p in preds], None, hi)
        head = ["qeccert 1", *(f"{k} {q.sha(out / f)}" for k, f in (("dem", "model.dem"), ("shots", "shots.txt"), ("upper", "upper.dem")))]
        body = [x for i, c in enumerate(certs) for x in (f"shot {i}", *c)]
        (out / "cert.txt").write_text("\n".join([*head, *body, "end", ""]), encoding="utf-8", newline="\n")
        code, text, err = q.check(out, "--time")
        if code:
            raise SystemExit(f"checker exit {code}: {err or text[-300:]}")
        v = q.verdicts(text)
    kind = []
    for x, b in zip(v, belief, strict=True):
        assert b != "holds" or x[0] == "correct"
        kind.append("holds" if x[0] == "correct" else "refuted" if x[0] == "refutable" else b)
    many = [n for n in leaves if n > 1]
    fails = [i for i, k in enumerate(kind) if k == "refuted"]
    assert all(v[i][0] == "refutable" and len(certs[i]) == 2 for i in fails)       # the checker accepted one packing
    res = dict(experiment="/".join(E.parts[-4:]), prior=prior, shots=len(dets), eps=float(eps), nodes=int(nodes), detectors=model.m, mechanisms=len(model.mechs),
               largest_mechanism=max(len(e.dets) for e in model.mechs), verdicts=dict(Counter(kind)), one_leaf=leaves.count(1), trees=len(many),
               leaves=spread(many), check_ms=spread([int(x[-1]) / 1e6 for x in v]),
               generate_ms=spread(made), seconds_generate=round(sum(made) / 1000, 1), kilobytes=spread([sum(len(x) + 1 for x in c) / 1000 for c in certs]),
               refuted_unrounded=sum(refuted_unrounded(hi, certs[i], int(v[i][1]), robust.AROUND) for i in fails))
    Path(out_file).write_text(json.dumps(res, indent=1) + "\n", encoding="utf-8", newline="\n")
    print(json.dumps(res), flush=True)


if __name__ == "__main__":
    main(*sys.argv[1:])
