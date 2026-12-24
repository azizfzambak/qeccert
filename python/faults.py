"""Realistic decoder faults and mixed-up certificates, judged against explicit lightest faults of both classes.

    python faults.py OUT.json D P SHOTS

Decoder faults change only the decoder; the reference model stays as it is.
  random flip       5 % of the predictions inverted
  stale weights     10 % of the mechanisms have the weight of a ten times higher error rate
  greedy matching   fired detectors are paired in the order of their distance instead of optimally
  boundary shift    every boundary edge is attached to the next detector (off by one)
  observable label  on 1 of every 4 mechanisms that flip the observable, the decoder does not know it
Certificate faults keep the predictions of a correct decoder.
  certificates of the neighbouring shot; one detector of every shot inverted after certification
"""
import json
import sys
import tempfile
from dataclasses import replace
from pathlib import Path

import numpy as np

import qectool as q


def predict(model, mechs, dets):
    return np.array([len(p) for p in q.decode(replace(model, mechs=tuple(mechs)), dets)[1]])


def greedy(model, dets):
    B = model.m
    dist = np.full((B + 1, B + 1), np.inf); par = np.zeros((B + 1, B + 1), dtype=int)
    np.fill_diagonal(dist, 0)
    for e in model.mechs:
        a, b = e.dets[0], e.dets[1] if len(e.dets) == 2 else B
        if e.weight < dist[a, b]:
            dist[a, b] = dist[b, a] = e.weight; par[a, b] = par[b, a] = len(e.obs)
    for k in range(B + 1):
        alt = dist[:, k:k + 1] + dist[k:k + 1, :]
        less = alt < dist
        dist = np.where(less, alt, dist); par = np.where(less, par[:, k:k + 1] ^ par[k:k + 1, :], par)
    res = []
    for s in dets:
        f = np.flatnonzero(s)
        pairs = sorted((dist[a, b], a, b) for i, a in enumerate(f) for b in [*f[i + 1:], B])
        free, bit = set(f), 0
        for _, a, b in pairs:
            if a in free and (b == B or b in free):
                free -= {a, b}; bit ^= par[a, b]
        res.append(bit)
    return np.array(res)


def audit(model, dets, pred, spoil=None):
    """Verdict counts, split by where the prediction lies according to explicit lightest faults."""
    idx = [np.flatnonzero(r).tolist() for r in dets]
    with tempfile.TemporaryDirectory() as t:
        out = Path(t)
        q.write_inputs(out, model, idx, [[0] * int(x) for x in pred], None)
        q.certify(out, "--faults", str(out / "faults.txt"))
        w = q.fault_weights(model, dets, out / "faults.txt")
        if spoil:
            w = spoil(out, w)
        code, text, err = q.check(out)
        if code == 2:
            raise SystemExit(err)
        kind = np.array([v[0] for v in q.verdicts(text)])
    i = np.arange(len(pred))
    own, other = w[i, pred], w[i, 1 - pred]
    truth = np.where(own < other, "right class", np.where(own > other, "other class", "tie"))
    table = {t: {k: int(((truth == t) & (kind == k)).sum()) for k in np.unique(kind[truth == t])} for t in np.unique(truth)}
    false = int(((kind == "correct") & (own >= other)).sum() + ((kind == "wrong") & (own <= other)).sum())
    return dict(by_class=table, false_verdicts=false)


def main(out_file, d, p, n):
    c = q.memory(d, p)
    model = q.graphlike(c)
    dets, _ = q.sample(c, n, 11)
    rng = np.random.default_rng(11)
    good = predict(model, model.mechs, dets)
    stale = rng.random(len(model.mechs)) < 0.1
    shift = 2 * round(np.log(10) / 0.1)
    flips = [j for j, e in enumerate(model.mechs) if e.obs]
    blind = set(flips[::4])
    res = {
        "none": audit(model, dets, good),
        "random flip": audit(model, dets, good ^ (rng.random(n) < 0.05)),
        "stale weights": audit(model, dets, predict(model, [
            replace(e, weight=max(2, e.weight - shift)) if s else e for e, s in zip(model.mechs, stale)], dets)),
        "greedy matching": audit(model, dets, greedy(model, dets)),
        "boundary shift": audit(model, dets, predict(model, [
            replace(e, dets=((e.dets[0] + 1) % model.m,)) if len(e.dets) == 1 else e for e in model.mechs], dets)),
        "observable label": audit(model, dets, predict(model, [
            replace(e, obs=()) if j in blind else e for j, e in enumerate(model.mechs)], dets)),
    }

    def neighbour(out, w):
        head, *parts = (out / "cert.txt").read_text(encoding="utf-8").removesuffix("end\n").split("\nshot ")
        bodies = [x.rstrip("\n").split("\n", 1)[1] for x in parts]
        bodies = bodies[1:] + bodies[:1]
        (out / "cert.txt").write_text(head + "".join(f"\nshot {i}\n{b}" for i, b in enumerate(bodies)) + "\nend\n", encoding="utf-8", newline="\n")
        return w

    def moved(out, w):
        new = dets.copy()
        new[np.arange(n), rng.integers(0, model.m, n)] ^= True
        idx = [np.flatnonzero(r).tolist() for r in new]
        cert = (out / "cert.txt").read_text(encoding="utf-8")
        q.write_inputs(out, model, idx, [[0] * int(x) for x in good], None)
        q.certify(out, "--faults", str(out / "faults.txt"))          # only for the true class weights of the new shots
        w = q.fault_weights(model, new, out / "faults.txt")
        l = cert.split("\n", 3); l[2] = "shots " + q.sha(out / "shots.txt")
        (out / "cert.txt").write_text("\n".join(l), encoding="utf-8", newline="\n")
        return w

    res["certificate of the next shot"] = audit(model, dets, good, neighbour)
    res["syndrome changed after certification"] = audit(model, dets, good, moved)
    r = dict(d=d, p=p, shots=n, cases=res)
    Path(out_file).write_text(json.dumps(r, indent=1), encoding="utf-8", newline="\n")
    print(json.dumps(r, indent=1))


if __name__ == "__main__":
    main(sys.argv[1], int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4]))
