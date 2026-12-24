"""Random damage to certificate, shot and model files.

    python fuzz.py OUT.json RUNS SEED

Every run changes one digit of a file, or makes 1 to 4 edits (replace, delete, insert, copy a piece), and updates the hashes, so
that the change reaches the parser and the checker. Checked: the exit code is 0, 1 or 2; an exit code 0 or 1
comes with one verdict per shot; no verdict contradicts the class minima that a dynamic programme over all
syndromes computes for the changed model and shots.
"""
import json
import random
import sys
import tempfile
from collections import Counter
from pathlib import Path

import qectool as q

INF = 10**18


def minima(dem: str):
    """Minimum weight for every (syndrome, class), by adding one mechanism after the other."""
    head, *rows = [list(map(int, l.split()[1:])) for l in dem.splitlines()[1:-1]]
    m = head[0]
    best = {0: 0}
    for w, a, *v in rows:
        x = sum(1 << i for i in v[:a]) | sum(1 << (m + i) for i in v[a + 1:])
        new = dict(best)
        for b, y in best.items():
            if y + w < new.get(b ^ x, INF):
                new[b ^ x] = y + w
        best = new
    return m, best


def damage(r, text):
    if r.random() < 0.5:   # one digit, so that the file usually stays well formed
        i = r.choice([i for i, c in enumerate(text) if c.isdigit()])
        return text[:i] + r.choice("0123456789") + text[i + 1:]
    for _ in range(r.randint(1, 4)):
        i = r.randrange(len(text)); j = min(len(text), i + r.randint(1, 12)); k = r.randrange(len(text))
        text = r.choice([lambda: text[:i] + r.choice("0123456789 \nTCPwcaho-") + text[i + 1:], lambda: text[:i] + text[j:],
                         lambda: text[:k] + text[i:j] + text[k:], lambda: text[:i] + r.choice("0123456789 ") + text[i:]])()
    return text


def small(r):
    m = r.randint(3, 6)
    phi = [r.randint(0, 1) for _ in range(m)]
    ms = []
    for _ in range(r.randint(8, 14)):
        d = tuple(sorted(r.sample(range(m), r.choice([1, 2, 2]))))
        bit = r.randint(0, 1) if len(d) == 1 else phi[d[0]] ^ phi[d[1]]
        ms.append(q.Mechanism(d, (0,) if bit else (), 2 * r.randint(1, 60)))
    return q.Model(m, 1, tuple(ms))


def main(out_file, runs, seed):
    r, count = random.Random(seed), Counter()
    with tempfile.TemporaryDirectory() as t:
        out = Path(t)
        for i in range(runs):
            if i % 20 == 0:
                model = small(r)
                fired = [[d for d in range(model.m) if r.random() < 0.4] for _ in range(6)]
                q.write_inputs(out, model, fired, [[0] * r.randint(0, 1) for _ in fired], None)
                q.certify(out)
                files = {f: (out / f).read_text(encoding="utf-8") for f in ("model.dem", "shots.txt", "cert.txt")}
            target = r.choice(["cert.txt", "cert.txt", "shots.txt", "model.dem"])
            new = files | {target: damage(r, files[target])}
            for f, s in new.items():
                (out / f).write_text(s, encoding="utf-8", newline="\n")
            if target != "cert.txt":
                l = new["cert.txt"].split("\n")
                l[1], l[2] = "dem " + q.sha(out / "model.dem"), "shots " + q.sha(out / "shots.txt")
                (out / "cert.txt").write_text("\n".join(l), encoding="utf-8", newline="\n")
            code, text, err = q.check(out)
            if code not in (0, 1, 2) or (code == 2 and not err.startswith("REJECTED")):
                raise SystemExit(f"run {i}: exit code {code}, {err}")
            count[target, "unchanged" if new == files else ["accepted", "shot rejected", "file refused"][code]] += 1
            if code == 2:
                continue
            m, best = minima(new["model.dem"])
            shots = [list(map(int, l.split()[1:])) for l in new["shots.txt"].splitlines()[1:-1]]
            ver = q.verdicts(text)
            assert len(ver) == len(shots)
            for (a, *v), x in zip(shots, ver):
                s, p = sum(1 << d for d in v[:a]), sum(1 << (m + o) for o in v[a + 1:])
                own = best.get(s | p, INF)
                other = min((y for b, y in best.items() if b & ((1 << m) - 1) == s and b != s | p), default=INF)
                n = list(map(int, x[1:3])) if x[0] in ("correct", "wrong") else [int(x[1])] if x[0] == "radius" else []
                ok = {"correct": lambda: own <= n[1] < n[0] <= other and (x[4] == "-" or n[1] == min(own, other)),
                      "wrong": lambda: other <= n[0] < n[1] <= own, "radius": lambda: n[0] <= other, "rejected": lambda: True}[x[0]]()
                if not ok:
                    raise SystemExit(f"FALSE VERDICT in run {i}: {x}, minima {own} {other}")
                count["verdicts", x[0]] += 1
    res = dict(runs=runs, seed=seed, outcome={f"{a}: {b}": c for (a, b), c in sorted(count.items())}, false_verdicts=0)
    Path(out_file).write_text(json.dumps(res, indent=1), encoding="utf-8", newline="\n")
    print(json.dumps(res))


if __name__ == "__main__":
    main(sys.argv[1], int(sys.argv[2]), int(sys.argv[3]))
