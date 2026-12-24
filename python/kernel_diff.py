"""Differential test: replay a few shots inside the Lean kernel and compare with the compiled binary.

    python kernel_diff.py RUN_DIR N [SEED]

RUN_DIR holds model.dem, shots.txt, cert.txt. With SEED these are written first: N shots of a circuit-level d = 3
memory experiment (p = 0.003), with every third prediction inverted so that `wrong` occurs too. Writes a Lean file with one `decide +kernel` theorem per
shot that states the binary's verdict, compiles it, and records success in RUN_DIR/kernel.json. A mismatch is a compile error.
"""
import json
import subprocess
import sys
from pathlib import Path

import qectool as q


def lst(xs):
    return "[" + ", ".join(map(str, xs)) + "]"


def take(v):
    return v[1:1 + v[0]], v[1 + v[0]:]


def packing(tok, twist):
    """Lean source for `[C n links…] [T|P n items…]`."""
    cut = next((i for i, t in enumerate(tok) if t in ("T", "P")), len(tok))
    chain, items = [], []

    def own_rows(own):
        for o, t in twist:
            if o in own:
                own = t + own
        return own
    if cut:
        v = list(map(int, tok[2:cut]))
        for _ in range(int(tok[1])):
            y, (own, v) = v[0], take(v[1:])
            chain.append(f"⟨{y}, {lst(own_rows(own))}⟩")
    if cut < len(tok):
        tree, v = tok[cut] == "T", list(map(int, tok[cut + 2:]))
        for _ in range(int(tok[cut + 1])):
            a = v.pop(0) if tree else 0
            y, (own, v) = v[0], take(v[1:])
            items.append(f"{{ arity := {a}, y := {y}, own := {lst(own_rows(own) if tree else own)} }}")
    return f"{{ chain := {lst(chain)}, items := {lst(items)} }}"


def main(run: Path, n: int):
    dem = [list(map(int, l.split()[1:])) for l in (run / "model.dem").read_text(encoding="utf-8").splitlines()[1:-1]]
    m, _, k = dem[0]
    cols = []
    for w, *v in dem[1:]:
        d, v = take(v)
        o, _ = take(v)
        cols.append(f"⟨{lst(d + [m + x for x in o])}, {w}⟩")
    shots = [list(map(int, l.split()[1:])) for l in (run / "shots.txt").read_text(encoding="utf-8").splitlines()[1:-1]]
    verdicts = q.check(run)[1].splitlines()
    twist, parts, cur = [], [], None
    for l in (run / "cert.txt").open():
        t = l.split()
        if t[0] == "twist":
            twist.append((int(t[1]), list(map(int, t[3:]))))
        elif t[0] == "shot" and len(t[1]) < 20:
            parts.append(cur := [])
            if len(parts) > n:
                break
        elif cur is not None and t[0] != "end":
            cur.append(t)
    src = ["import QecCert.Exec", "open QecCert", f"def D : SDem := {{ m := {m}, k := {k}, cols := #["
           + ", ".join(cols) + "] }"]
    for i in range(n):
        fired, rest = take(shots[i])
        pred, _ = take(rest)
        c, opp = [], []
        for t in parts[i]:
            if t[0] == "o":
                opp.append(packing(t[1:], twist))
            elif t[0] in "wc":
                c.append(f"{'witness' if t[0] == 'w' else 'counter'} := some {lst(t[2:])}")
            else:
                c.append(f"{'synd' if t[0] == 'h' else 'same'} := some {packing(t[1:], twist)}")
        c.append(f"opp := some {lst(opp)}")
        v = verdicts[i].split()[1:]
        want = {"correct": lambda: f".correct {v[1]} {v[2]} {v[3]} {'true' if v[4] == 'optimal' else 'false'}",
                "wrong": lambda: f".wrong {v[1]} {v[2]} {v[3]}", "radius": lambda: f".radiusOnly {v[1]}",
                "rejected": lambda: ".rejected"}[v[0]]()
        src.append(f"theorem shot{i} : verdict D {lst(fired)} {lst(pred)} {{ {', '.join(c)} }} = {want} := by"
                   " decide +kernel")
    f = run / "Kernel.lean"
    f.write_text("\n".join(src) + "\n", encoding="utf-8", newline="\n")
    r = subprocess.run(["lake", "env", "lean", "-M", "9000", f.resolve()], cwd=q.ROOT / "lean", capture_output=True, text=True)
    if r.returncode == 0:
        (run / "kernel.json").write_text(json.dumps(dict(shots=n, verdicts=[v.split()[1] for v in verdicts[:n]])), encoding="utf-8", newline="\n")
        print(f"kernel agrees with the binary on {n} shots: {[v.split()[1] for v in verdicts[:n]]}")
    elif "error" in r.stdout:
        print("MISMATCH", r.stdout[-2000:])
    else:
        print(f"Lean did not finish (exit {r.returncode}), no comparison made", r.stderr[-500:])
    return r.returncode


def sample(run: Path, n: int, seed: int):
    c = q.memory(3, 0.003)
    model = q.graphlike(c)
    fired, pred, _ = q.decode(model, q.sample(c, n, seed)[0])
    pred = [([] if x else [0]) if i % 3 == 2 else x for i, x in enumerate(pred)]
    q.write_inputs(run, model, fired, pred, None)
    q.certify(run)


if __name__ == "__main__":
    if len(sys.argv) > 3:
        sample(Path(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]))
    sys.exit(main(Path(sys.argv[1]), int(sys.argv[2])))
