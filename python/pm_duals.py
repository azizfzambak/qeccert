"""Certificates whose packings are PyMatching's own dual values (certifier/pm_duals.cpp).

    python pm_duals.py OUT.json D ROUNDS P SHOTS SEED STEP        simulated rotated surface-code memory

The explicit faults come from PyMatching too: it decodes both classes, and the lighter one is the prediction. Compared with `certify`:
number of proven shots, whether the bound is the weight of a lightest fault of the other class, certificate size and time.
"""
import json
import subprocess
import sys
import tempfile
import time
from pathlib import Path

import numpy as np
import pymatching

import qectool as q

TOOL = q.ROOT / f"certifier/pm_duals{q.EXE}"


def both(model, dets):
    """Lightest faults of both classes from PyMatching with the observable as a detector: weights, and for each class a 0/1 matrix."""
    phi = np.zeros(model.m, dtype=int) - 1
    nb = [[] for _ in range(model.m)]
    for e in model.mechs:
        if len(e.dets) == 2:
            a, b = e.dets
            nb[a].append((b, len(e.obs))); nb[b].append((a, len(e.obs)))
    for r in range(model.m):
        stack = [] if phi[r] >= 0 else [r]
        if stack:
            phi[r] = 0
        while stack:
            x = stack.pop()
            for y, o in nb[x]:
                if phi[y] < 0:
                    phi[y] = phi[x] ^ o; stack.append(y)
                elif phi[y] != phi[x] ^ o:
                    raise ValueError("not matchable by boundary splitting")
    g = pymatching.Matching()
    for j, e in enumerate(model.mechs):
        nodes = [*e.dets, *([model.m] if (len(e.obs) + phi[list(e.dets)].sum()) % 2 else [])]
        kw = dict(fault_ids={j}, weight=e.weight, merge_strategy="smallest-weight")
        if len(nodes) == 2:
            g.add_edge(*nodes, **kw)
        elif nodes:
            g.add_boundary_edge(nodes[0], **kw)
    g.ensure_num_fault_ids(len(model.mechs))
    flip = dets.astype(int) @ phi % 2
    w = np.array([e.weight for e in model.mechs])
    F = [g.decode_batch(np.c_[dets, flip ^ c].astype(np.uint8)) for c in (0, 1)]
    return np.array([f.astype(np.int64) @ w for f in F]).T, F


def classes(model, dets):
    """Class of the lightest fault, weights of both classes, and that fault as a list of mechanisms."""
    W, F = both(model, dets)
    best = W.argmin(1)
    return best, W, [np.flatnonzero(F[c][i]).tolist() for i, c in enumerate(best)]


def certify(out, other):
    """Write out/cert.txt for the shots in out, whose correction is in witness.txt, with packings for the classes `other`."""
    (out / "classes.txt").write_text("\n".join(map(str, other)) + "\n", encoding="utf-8", newline="\n")
    subprocess.run([TOOL, out / "model.dem", out / "shots.txt", out / "classes.txt", out / "opp.txt", out / "stats.csv"], check=True)
    opp = (out / "opp.txt").read_text(encoding="utf-8").splitlines()
    head = [opp.pop(0)] if opp and opp[0].startswith("twist") else []
    wit = (out / "witness.txt").read_text(encoding="utf-8").splitlines()
    body = [x for i, (w, o) in enumerate(zip(wit, opp, strict=True)) for x in (f"shot {i}", "w " + w, o)]
    (out / "cert.txt").write_text("\n".join(["qeccert 1", f"dem {q.sha(out / 'model.dem')}", f"shots {q.sha(out / 'shots.txt')}", *head, *body, "end", ""]), encoding="utf-8", newline="\n")


def certify_robust(out, nodes=0, look=8):
    """Write out/cert.txt for the box between out/model.dem and out/upper.dem. Shots that one fault does not settle get a branch
    certificate if a tree with at most `nodes` nodes is found. `look` candidates for a branch are tried one step ahead."""
    subprocess.run([TOOL, "robust", out / "model.dem", out / "shots.txt", out / "upper.dem", out / "body.txt", str(nodes), str(look)], check=True)
    head = ["qeccert 1", *(f"{k} {q.sha(out / f)}" for k, f in (("dem", "model.dem"), ("shots", "shots.txt"), ("upper", "upper.dem"))), ""]
    (out / "cert.txt").write_text("\n".join(head) + (out / "body.txt").read_text(encoding="utf-8") + "end\n", encoding="utf-8", newline="\n")


def certify_span(out, gens, nodes=1000):
    """Write out/cert.txt for the set that `gens` generate, a list of (file name in `out`, is it a point)."""
    kind = ["point" if p else "direction" for _, p in gens]
    (out / "gens.txt").write_text("".join(f"{k} {out / f}\n" for k, (f, _) in zip(kind, gens)), encoding="utf-8", newline="\n")
    subprocess.run([TOOL, "span", out / "model.dem", out / "shots.txt", out / "gens.txt", out / "body.txt", str(nodes)], check=True)
    head = ["qeccert 1", f"dem {q.sha(out / 'model.dem')}", f"shots {q.sha(out / 'shots.txt')}", *(f"{k} {q.sha(out / f)}" for k, (f, _) in zip(kind, gens)), ""]
    (out / "cert.txt").write_text("\n".join(head) + (out / "body.txt").read_text(encoding="utf-8") + "end\n", encoding="utf-8", newline="\n")
    return [f"--{k}={out / f}" for k, (f, _) in zip(kind, gens)]


def run(model, dets, step):
    best, W, faults = classes(model, dets)
    fired = [np.flatnonzero(r).tolist() for r in dets]
    res = {}
    for name in ("pymatching", "certify"):
        with tempfile.TemporaryDirectory() as t:
            out = Path(t)
            q.write_inputs(out, model, fired, [[0] * int(p) for p in best], faults)
            certify(out, 1 - best) if name == "pymatching" else q.certify(out)
            code, text, err = q.check(out, "--time")
            if code:
                raise SystemExit(f"{name}: checker exit {code}: {err or text[-300:]}")
            v = q.verdicts(text)
            s = np.genfromtxt(out / "stats.csv", delimiter=",", names=True)
            ns = s["decode_ns"] + s["write_ns"] if name == "pymatching" else s["gen_ns"]
            size = [len(l) for l in (out / "cert.txt").read_text(encoding="utf-8").splitlines() if l.startswith("o ")]
            other = W[np.arange(len(best)), 1 - best]
            bound = np.array([int(x[1]) for x in v])
            res[name] = dict(correct=sum(x[0] == "correct" for x in v), radius=sum(x[0] == "radius" for x in v), bound_exact=int((bound == other).sum()),
                             largest_loss=float((other - bound).max() / 2 * float(step)), generate_us_mean=round(float(ns.mean()) / 1000, 1),
                             generate_us_p99=round(float(np.quantile(ns, 0.99)) / 1000, 1), check_us_mean=round(np.mean([int(x[-1]) for x in v]) / 1000, 1),
                             packing_bytes_mean=round(float(np.mean(size)), 1))
            if name == "pymatching":
                res[name]["decode_only_us_mean"] = round(float(s["decode_ns"].mean()) / 1000, 1)
    return dict(shots=len(dets), detectors=model.m, mechanisms=len(model.mechs), fired_mean=round(float(dets.sum(1).mean()), 2), **res)


def main(out_file, d, rounds, p, shots, seed, step):
    c = q.memory(int(d), float(p), int(rounds))
    dets, _ = q.sample(c, int(shots), int(seed))
    t = time.time()
    res = dict(d=int(d), rounds=int(rounds), p=float(p), seed=int(seed), step=step, **run(q.graphlike(c, step), dets, step))
    Path(out_file).write_text(json.dumps(res, indent=1), encoding="utf-8", newline="\n")
    print(json.dumps(res), round(time.time() - t, 1), flush=True)


if __name__ == "__main__":
    main(*sys.argv[1:])
