"""python test_recheck.py RECHECK HINTS_PROGRAM DATASET   tests of the parts of the Lean checker that no theorem covers, and of its power to refuse"""
import random, subprocess, sys, tempfile
from fractions import Fraction
from decimal import Decimal
from pathlib import Path
import numpy as np, stim
exe, hint, data = sys.argv[1], sys.argv[2], Path(sys.argv[3])
run = lambda *a: subprocess.run([str(x) for x in a], capture_output=True, text=True, check=True).stdout
# 1. the model is read as Stim reads it
for e in sorted(data.glob("d*_r10")):
    dem = stim.DetectorErrorModel.from_file(str(e / "model.dem")); want = []
    for i in dem.flattened():
        if i.type == "error":
            f = 0
            for t in i.targets_copy():
                if not t.is_separator(): f ^= 2 << t.val if t.is_relative_detector_id() else 1
            want.append((f, i.args_copy()[0]))
    out = run(exe, "--print", e / "model.dem").split("\n"); got = [tuple(map(int, l.split())) for l in out[1:] if l]
    assert int(out[0]) == dem.num_detectors and [g[0] for g in got] == [w[0] for w in want], e
    assert all(float(Fraction(a, a + b)) == p for (_, a, b), (_, p) in zip(got, want)), e
    print(e.name, len(got), "mechanisms read as by Stim")
# 2. small random models: the definition against enumeration in Python, the decision against both
rng = random.Random(1); proven = near = wrong = limits = low = tight = 0
with tempfile.TemporaryDirectory() as d:
    d = Path(d)
    for case in range(150):
        n, m = rng.randint(2, 5), rng.randint(4, 10); M = []
        for _ in range(m):
            dets = sorted(rng.sample(range(n), rng.randint(1, min(3, n)))); M.append((dets, rng.random() < .4, f"0.{rng.randint(1, 499):03d}"))
        M += [([v], False, "0.01") for v in range(n)]
        (d / "m.dem").write_text("".join(f"error({p}) {' '.join(f'D{v}' for v in D)}{' L0' if o else ''}\n" for D, o, p in M) + "error(0) D0 L0\n")
        s = rng.randrange(2 ** n); z = {0: 0, 1: 0}
        ps = [Fraction(p) for *_, p in M]; masks = [sum(1 << v for v in D) | o << n for D, o, _ in M]; table = {0: Fraction(1)}
        for f, p in zip(masks, ps):
            new = {}
            for x, w in table.items():
                new[x] = new.get(x, 0) + w * (1 - p); new[x ^ f] = new.get(x ^ f, 0) + w * p
            table = new
        z = [table.get(s | c << n, 0) for c in (0, 1)]
        if case < 25:
            w = list(map(int, run(exe, "--weights", d / "m.dem", s).split())); scale = Fraction(1)
            for *_, p in M: scale *= 10 ** len(p.split(".")[1])
            assert [Fraction(x) / scale for x in w] == z, "definition"
        (d / "e.b8").write_bytes(s.to_bytes((n + 7) // 8, "little"))
        for a in (0, 1):
            cuts = [0] * n if case % 2 else [rng.randrange(2 ** n) << 1 for _ in range(n)]
            (d / "h").write_text(f"0 {a} 0 8 8 0 " + " ".join(map(str, cuts)) + " 0 0" * (2 * n) + "\n")
            word = run(exe, d / "m.dem", d / "e.b8", d / "h").split("\n")[1].split()[2]
            r = run(exe, "--risk", d / "m.dem", d / "e.b8", d / "h").split("\n")[1].split()[2]
            if r != "none": limits += 1; low += Fraction(int(r), 10 ** 12) * (z[0] + z[1]) < z[1 - a]; tight += Fraction(int(r), 10 ** 12) * (z[0] + z[1]) <= z[1 - a] + (z[0] + z[1]) / 10 ** 9
            if word == "proven": proven += 1; wrong += z[a] <= z[1 - a]
            elif z[a] > z[1 - a]: near += 1
print("small models: proven", proven, "wrong", wrong, "true but not proven", near); assert wrong == 0 and near == 0
print("risk limits:", limits, "below the true risk", low, "within 1e-9 of it", tight); assert low == 0
