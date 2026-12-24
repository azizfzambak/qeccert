"""Random damage to the files of robust and path verdicts.

    python fuzz_ranges.py OUT.json RUNS SEED

As in fuzz.py, but with two model files. No verdict may contradict an enumeration of all faults for the changed models. For a box, the
model that is best for a fault has its lower weights on it and the upper ones elsewhere. Along a path, the order of two faults can change
only where their weights cross; there the stored weights are tested, and at both ends and in the middle every admissible rounding.
"""
import json
import random
import subprocess
import sys
import tempfile
from collections import Counter, defaultdict
from pathlib import Path

import pm_duals
import qectool as q
from fuzz import damage

E = 2


def small(r):
    m = r.randint(2, 4)
    phi = [r.randint(0, 1) for _ in range(m)]
    keys = {((0,), ()), ((0,), (0,))}       # both classes possible, and below: every detector connected to the boundary
    keys |= {((i, i + 1), (0,) if phi[i] ^ phi[i + 1] else ()) for i in range(m - 1)}
    while len(keys) < 7:
        d = tuple(sorted(r.sample(range(m), r.choice([1, 2, 2]))))
        bit = r.randint(0, 1) if len(d) == 1 else phi[d[0]] ^ phi[d[1]]
        keys.add((d, (0,) if bit else ()))
        if m == 2 and len(keys) == 5:
            break
    keys = sorted(keys)
    build = lambda w: q.Model(m, 1, tuple(q.Mechanism(*k, x) for k, x in zip(keys, w)))
    a = [2 * r.randint(1, 40) for _ in keys]
    return build(a), build([x + 2 * r.randint(0, 6) for x in a]), build([max(0, x + 2 * r.randint(-20, 20)) for x in a])


def rows(text):
    return [list(map(int, l.split()[1:])) for l in text.splitlines()[1:-1]]


def faults(dem):
    """Lists of mechanisms by syndrome and class, and the weights."""
    (m, *_), *ms = rows(dem)
    x = [sum(1 << i for i in v[:a]) | sum(1 << (m + i) for i in v[a + 1:]) for _, a, *v in ms]
    res = defaultdict(list)
    for s in range(1 << len(ms)):
        f, b = [j for j in range(len(ms)) if s >> j & 1], 0
        for j in f:
            b ^= x[j]
        res[b].append(frozenset(f))
    return m, res, [r[0] for r in ms]


def beaten(own, other, lo, hi):
    """Smallest weight of a fault in `other` minus the smallest one in `own`, over the box."""
    gap = lambda f: sum(lo[j] for j in f) - min((sum(lo[j] if j in f else hi[j] for j in g) for g in own), default=10**18)
    return min(map(gap, other), default=10**18)


def true(verdict, own, other, a, b, path):
    kind = verdict[0]
    if kind in ("undecided", "rejected"):
        return True
    if not path:
        if kind == "correct":
            return own and 0 < int(verdict[1]) <= beaten(own, other, a, b)
        if kind == "wrong":
            return other and 0 < int(verdict[1]) <= beaten(other, own, a, b)
        return beaten(own, other, a, b) <= -int(verdict[1]) < 0
    at = lambda p, q, e=0: [p * x + q * y + (p + q) * e for x, y in zip(a, b)]
    if kind == "refutable":
        p, q_ = map(int, verdict[1:3])
        return p + q_ > 0 and other and beaten(other, own, at(p, q_), at(p, q_, E)) > 0
    line = lambda f: (sum(a[j] for j in f), sum(b[j] for j in f))
    cuts = {(abs(v[1] - u[1]), abs(v[0] - u[0])) for u in map(line, own) for v in map(line, other) if (v[0] - u[0]) * (v[1] - u[1]) < 0}
    return own and all(beaten(own, other, at(*c), at(*c)) > 0 for c in cuts) and \
        all(beaten(own, other, at(*c), at(*c, E)) > 0 for c in ((1, 0), (1, 1), (0, 1)))


def main(out_file, runs, seed):
    r, count = random.Random(seed), Counter()
    with tempfile.TemporaryDirectory() as t:
        out = Path(t)
        for i in range(runs):
            if i % 20 == 0:
                path = i % 40 == 0
                lo, hi, end = small(r)
                other = end if path else hi
                fired = [[d for d in range(lo.m) if r.random() < 0.5] for _ in range(6)]
                q.write_inputs(out, lo, fired, [[0] * r.randint(0, 1) for _ in fired], None, other)
                extra = [str(E)] if path else []
                subprocess.run([pm_duals.TOOL, "path" if path else "robust", *(out / f for f in ("model.dem", "shots.txt", "upper.dem", "body.txt")), *extra], check=True)
                files = {f: (out / f).read_text(encoding="utf-8") for f in ("model.dem", "shots.txt", "upper.dem", "body.txt")}
            target = r.choice(["body.txt", "body.txt", "body.txt", "shots.txt", "model.dem", "upper.dem"])
            new = files | {target: damage(r, files[target])}
            for f, s in new.items():
                (out / f).write_text(s, encoding="utf-8", newline="\n")
            sha = lambda f: q.sha(out / f)
            word = f"path {E}" if path else "upper"
            (out / "cert.txt").write_text(f"qeccert 1\ndem {sha('model.dem')}\nshots {sha('shots.txt')}\n{word} {sha('upper.dem')}\n{new['body.txt']}end\n", encoding="utf-8", newline="\n")
            code, text, err = q.check(out, *([f"--path={E}"] if path else []))
            if code not in (0, 1, 2) or (code == 2 and not err.startswith("REJECTED")):
                raise SystemExit(f"run {i}: exit code {code}, {err}")
            name = "path" if path else "box"
            count[name, "unchanged" if new == files else ["accepted", "shot rejected", "file refused"][code]] += 1
            if code == 2:
                continue
            m, f, a = faults(new["model.dem"])
            b = [x[0] for x in rows(new["upper.dem"])[1:]]
            shots, ver = rows(new["shots.txt"]), q.verdicts(text)
            assert len(ver) == len(shots)
            for (n, *v), x in zip(shots, ver):
                s, p = sum(1 << d for d in v[:n]), sum(1 << (m + o) for o in v[n + 1:])
                if not true(x, f[s | p], f[s | (p ^ 1 << m)], a, b, path):
                    raise SystemExit(f"FALSE VERDICT in run {i}: {x}")
                count[name + " verdicts", x[0]] += 1
    res = dict(runs=runs, seed=seed, outcome={f"{a}: {b}": c for (a, b), c in sorted(count.items())}, false_verdicts=0)
    Path(out_file).write_text(json.dumps(res, indent=1), encoding="utf-8", newline="\n")
    print(json.dumps(res))


if __name__ == "__main__":
    main(sys.argv[1], int(sys.argv[2]), int(sys.argv[3]))
