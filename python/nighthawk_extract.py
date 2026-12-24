"""Convert the pickled inputs of doi:10.5281/zenodo.21336494 (CC BY 4.0) to plain files.

    python nighthawk_extract.py PAPER_REPO OUT_DIR

Pickles can run code when loaded. This loader admits only `stim.Circuit`; every other class becomes an inert stub (the Qiskit
circuits are not needed). Per experiment: circuit.stim, dets.b8, obs.b8, info.json.
"""
import json
import pickle
import sys
from pathlib import Path

import numpy as np
import stim


class Stub:
    def __new__(cls, *a, **k):
        return object.__new__(cls)

    def __init__(self, *a, **k):
        pass

    def __call__(self, *a, **k):
        return Stub()

    def __setstate__(self, s):
        pass

    def __hash__(self):
        return id(self)

    def append(self, x):
        pass

    def extend(self, x):
        pass

    def __setitem__(self, k, v):
        pass


class Safe(pickle.Unpickler):
    def find_class(self, module, name):
        return stim.Circuit if module.startswith("stim") and name == "Circuit" else Stub


def load(p):
    with open(p, "rb") as f:
        return Safe(f).load()


def noiseless(circ):
    """Measurements without noise; the authors append them to the record as zeros."""
    n0 = n1 = 0
    for i in circ.flattened():
        if i.name in ("M", "MX", "MY", "MZ"):
            k, a = len(i.targets_copy()), i.gate_args_copy()
            if a and a[0] > 0:
                n1 += k
            else:
                n0 += k
    return n0, n1


def main(repo, out):
    for fig in ("fig2", "fig3", "fig7", "fig8", "fig10"):
        d = Path(repo) / "inputs" / fig
        b, raw = load(d / "circuits.pkl"), load(d / "device_results.pkl")
        if fig == "fig2":
            items = [(f"{g}_{i}", c, r, [g, *map(str, ix)]) for g in b["order"]
                     for i, (c, r, ix) in enumerate(zip(b["device_decode"][g], raw[g], b["device_index"][g]))]
        else:
            idx = b.get("index", b.get("code_index", b.get("case_index")))
            items = [(str(i), c, r, list(map(str, ix))) for i, (c, r, ix) in enumerate(zip(b["codes"], raw, idx))]
        for name, (depth, circ, _), bits, ix in items:
            n0, n1 = noiseless(circ)
            m = np.frombuffer("".join(bits).encode(), dtype=np.uint8).reshape(len(bits), -1) == 49
            if m.shape[1] != n1:
                raise SystemExit(f"{fig} {name}: {m.shape[1]} bits, {n1} noisy measurements")
            rec = np.concatenate([np.zeros((len(m), n0), dtype=bool), m[:, ::-1]], axis=1)     # reversed(bits + zeros)
            det, obs = circ.compile_m2d_converter().convert(measurements=rec, separate_observables=True)
            o = Path(out) / fig / name.replace(" ", "_").replace("/", "_")
            o.mkdir(parents=True, exist_ok=True)
            circ.to_file(str(o / "circuit.stim"))
            stim.write_shot_data_file(data=det, path=str(o / "dets.b8"), format="b8", num_detectors=det.shape[1])
            stim.write_shot_data_file(data=obs, path=str(o / "obs.b8"), format="b8", num_observables=obs.shape[1])
            (o / "info.json").write_text(json.dumps(dict(figure=fig, index=ix, depth=str(depth), shots=len(m), detectors=det.shape[1],
                                                         observables=obs.shape[1], fired_mean=round(float(det.sum(axis=1).mean()), 2))), encoding="utf-8", newline="\n")
        print(fig, len(items), flush=True)


if __name__ == "__main__":
    main(*sys.argv[1:])
