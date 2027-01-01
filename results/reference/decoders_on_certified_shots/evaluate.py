"""Tables and the check of the certificates.   python evaluate.py DATASET RUNS_FOLDER   (needs qecref 0.6.0)

Prints the counts for every decoder of RUNS_FOLDER and those of the data set, writes result.json next to this file, and lists the
certified shots on which a class-summing decoder (Guided Frontier `whole`, Frontier) decides otherwise.
"""
import json
import sys
from pathlib import Path

import numpy as np
import stim
from qecref import Certificates, compare

data, runs = Path(sys.argv[1]), Path(sys.argv[2])
bits = lambda f: stim.read_shot_data_file(path=str(f), format="b8", num_observables=1)[:, 0].astype(np.int8)
span = lambda x: f"{x[0]:.1f} ({x[1]:.1f} to {x[2]:.1f})"
out = {}
for d in (5, 7):
    sets = sorted(data.glob(f"d{d}_*"))
    certs = [Certificates.load(e / "certificates.csv") for e in sets]
    c = Certificates(*(np.concatenate([getattr(x, n) for x in certs]) for n in Certificates.COLUMNS))
    where = [(e.name, i) for e in sets for i in range(1000)]
    actual = np.concatenate([bits(e / "obs_flips_actual.b8") for e in sets])
    pred, note = {}, {}
    for r in sorted(p for p in runs.iterdir() if all((p / f"{e.name}.npz").exists() for e in sets)):
        z = [np.load(r / f"{e.name}.npz") for e in sets]
        pred[r.name] = np.concatenate([x["pred"] for x in z])
        note[r.name] = (int(sum(x["flag"].sum() for x in z)), float(1000 * np.concatenate([x["seconds"] for x in z]).mean()))
    for f in sorted(sets[0].glob("predicted_*.b8")):
        pred[f.stem[10:]] = np.concatenate([bits(e / f.name) for e in sets])
    ok = c.certified
    print(f"\n| d={d}, {len(c):,} shots | proven not optimal | proven optimal | open: differs from the guess | avoidable failures, estimate (proven) "
          f"| failures, certified | failures, open | flagged | ms per shot |\n|---|---|---|---|---|---|---|---|---|")
    for name, p in pred.items():
        r, bad = compare(c, p, actual), p != actual
        flag, ms = note.get(name, ("", ""))
        row = dict(r.as_dict(), open_differs=int((p != c.decision)[~ok].sum()), failures_certified=int(bad[ok].sum()), failures_open=int(bad[~ok].sum()))
        out.setdefault(f"d{d}", {})[name] = row
        print(f"| {name} | {r.not_optimal} | {r.optimal} | {row['open_differs']} of {r.open} | {span(r.expected_excess)} | {row['failures_certified']} "
              f"| {row['failures_open']} | {flag} | {ms if ms == '' else round(ms)} |")
    bad = c.decision != actual
    print(f"| reference | 0 | {ok.sum()} | 0 of {(~ok).sum()} | 0 | {bad[ok].sum()} | {bad[~ok].sum()} | | |")
    names = [n for n in ("tesseract_short", "guided_whole", "google_libra") if n in pred]
    for i, a in enumerate(names):
        for b in names[i + 1:]:
            x, y = [(pred[n] != c.decision) & ok for n in (a, b)]
            print(f"both {a} and {b} proven not optimal: {(x & y).sum()}")
    for n in ("guided_whole", "frontier"):
        if n in pred:
            for i in np.flatnonzero(ok & (pred[n] != c.decision)):
                best = max(c.p1_low[i], 1 - c.p1_high[i])
                print(f"CHECK {n} {where[i]}: reference {c.decision[i]}, its class has probability at least {best:.6f}; stage {c.stage[i]}; "
                      + ", ".join(f"{m} {pred[m][i]}" for m in pred if m != n))
Path(__file__).with_name("result.json").write_text(json.dumps(out, indent=1) + "\n")
