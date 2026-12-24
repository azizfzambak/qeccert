"""Compare the Lean definitions with a separately written enumeration, fault by fault.

    python spec_check.py OUT.json MODELS

For random small models (hyperedges, up to two observables, repeated mechanisms) Lean evaluates the definitions
of Spec.lean and Semantics.lean, and the counting versions of Plain.lean, on every one of the 2^n faults:
syndrome, class, weight and number of mechanisms. Python computes the same with bit masks. A misreading of a
definition, such as swapped rows or a lost parity, would show up as a difference.
"""
import json
import random
import subprocess
import sys
import tempfile
from pathlib import Path

import qectool as q

HEAD = """import QecCert.Plain
open QecCert Matrix
def bitsOf (n x : ℕ) : Fin n → ZMod 2 := fun j => if x.testBit j then 1 else 0
def num {k : ℕ} (v : Fin k → ZMod 2) : ℕ := ∑ i, if v i = 1 then 2 ^ (i : ℕ) else 0
/-- syndrome, class, weight, size by the matrix definitions; then syndrome, class, weight by counting -/
def table (D : SDem) : List (List ℕ) := (List.range (2 ^ D.cols.size)).map fun x =>
  let e := bitsOf D.cols.size x
  let F := (Finset.range D.cols.size).filter fun j => x.testBit j
  [num (D.toDEM.H *ᵥ e), num (D.toDEM.L *ᵥ e), weight D.toDEM.w e, faults e,
   ∑ d ∈ Finset.range D.m, (Plain.touching D F d % 2) * 2 ^ d,
   ∑ i ∈ Finset.range D.k, (Plain.touching D F (D.m + i) % 2) * 2 ^ i, Plain.cost D F]
"""


def model(r):
    m, k, n = r.randint(1, 5), r.randint(1, 2), r.randint(1, 7)
    rows = lambda: sorted(r.sample(range(m + k), r.randint(0, min(4, m + k))))
    return m, k, [(rows(), r.randint(0, 9)) for _ in range(n)]


def expected(m, k, cols):
    res = []
    for x in range(1 << len(cols)):
        mask = w = c = 0
        for j, (rows, y) in enumerate(cols):
            if x >> j & 1:
                w += y; c += 1
                for a in rows:
                    mask ^= 1 << a
        s, l = mask % (1 << m), mask >> m
        res.append([s, l, w, c, s, l, w])
    return res


def main(out_file, count):
    r = random.Random(17)
    models = [model(r) for _ in range(count)]
    src = [HEAD]
    for m, k, cols in models:
        c = ", ".join(f"⟨{rows}, {w}⟩" for rows, w in cols)
        src.append(f"#eval IO.println (toString (table {{ m := {m}, k := {k}, cols := #[{c}] }}))")
    with tempfile.TemporaryDirectory() as t:
        f = Path(t) / "Check.lean"
        f.write_text("\n".join(src) + "\n", encoding="utf-8", newline="\n")
        p = subprocess.run(["lake", "env", "lean", f], cwd=q.ROOT / "lean", capture_output=True, text=True)
    got = parse(p.stdout)
    if p.returncode or len(got) != count:
        raise SystemExit(p.stdout[-1500:] + p.stderr)
    bad = sum(a != expected(*b) for a, b in zip(got, models))
    res = dict(models=count, faults=sum(1 << len(c) for _, _, c in models), models_with_a_difference=bad)
    Path(out_file).write_text(json.dumps(res, indent=1), encoding="utf-8", newline="\n")
    print(json.dumps(res))


def parse(text):
    """The printed tables, one after the other."""
    dec, res, i = json.JSONDecoder(), [], 0
    while (i := text.find("[[", i)) >= 0:
        v, i = dec.raw_decode(text, i)
        res.append(v)
    return res


if __name__ == "__main__":
    main(sys.argv[1], int(sys.argv[2]))
