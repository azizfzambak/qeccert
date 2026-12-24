"""Distance of the decomposed model, as the shot in which no detector fired.

    python distance.py OUT.json D...
"""
import json
import sys
import tempfile
from dataclasses import replace
from pathlib import Path

import numpy as np

import qectool as q


def distance(d):
    """Unit weights (stored as 2), empty syndrome, prediction 'not flipped': the radius is twice the lower bound.
    An explicit undetected fault that flips the observable gives the upper bound."""
    model = q.graphlike(q.memory(d, 1e-3))
    model = replace(model, mechs=tuple(replace(e, weight=2) for e in model.mechs))
    with tempfile.TemporaryDirectory() as t:
        out = Path(t)
        q.write_inputs(out, model, [[]], [[]], [[]])
        q.certify(out, "--faults", str(out / "faults.txt"))
        code, text, err = q.check(out, "--time")
        size = (out / "cert.txt").stat().st_size
        upper = q.fault_weights(model, np.zeros((1, model.m), dtype=bool), out / "faults.txt")[0, 1]
    v = text.split("\n")[0].split()[1:]
    if code or v[0] != "correct":
        raise SystemExit(f"d={d}: {text} {err}")
    return dict(d=d, mechanisms=len(model.mechs), lower_bound=int(v[1]) / 2, explicit_logical_fault=int(upper) / 2,
                check_us=round(int(v[-1]) / 1e3), cert_bytes=size)


if __name__ == "__main__":
    res = [distance(int(d)) for d in sys.argv[2:]]
    Path(sys.argv[1]).write_text(json.dumps(res, indent=1), encoding="utf-8", newline="\n")
    print(json.dumps(res))
