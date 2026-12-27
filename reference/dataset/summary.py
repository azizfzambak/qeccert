"""Prints the tables of README.md from the files of the data set and writes summary.json.   python summary.py"""
import json
from pathlib import Path

import numpy as np
import stim

from qecref import Certificates, compare

HERE = Path(__file__).parent


def flips(path):
    return stim.read_shot_data_file(path=str(path), format="b8", num_observables=1)[:, 0].astype(np.uint8)


def join(parts):
    """Several sets as one."""
    return Certificates(*(np.concatenate([getattr(p, n) for p in parts]) for n in Certificates.COLUMNS))


def span(x):
    return f"{x[0]:.1f}" if round(x[0], 1) == round(x[1], 1) else f"{x[0]:.1f} to {x[1]:.1f}"


out = {}
for d in (5, 7):
    folders = sorted(HERE.glob(f"d{d}_*"))
    sets = [Certificates.load(f / "certificates.csv") for f in folders]
    actual = [flips(f / "obs_flips_actual.b8") for f in folders]
    print(f"\n| d={d} | shots | certified | median s | mean s |\n|---|---|---|---|---|")
    for f, c in zip(folders, sets):
        print(f"| `{f.name}` | {len(c)} | {c.certified.sum()} | {np.median(c.seconds):.2f} | {c.seconds.mean():.2f} |")
    print(f"\n| d={d}, {sum(map(len, sets)):,} shots | proven optimal | proven not optimal | no proof | expected failures (model) | avoidable (model) | observed failures |\n|---|---|---|---|---|---|---|")
    for name in sorted(p.stem for p in folders[0].glob("predicted_*.b8")):
        r = compare(join(sets), np.concatenate([flips(f / f"{name}.b8") for f in folders]), np.concatenate(actual))
        out.setdefault(f"d{d}", {})[name[10:]] = r.as_dict()
        print(f"| {name[10:]} | {r.optimal} | {r.not_optimal} | {r.open} | {span(r.expected_decoder)} | {span(r.expected_excess)} | {r.failures} |")
    print(f"| best possible (reference) | {r.certified} | 0 | {r.open} | {span(r.expected_best)} | 0 | {r.failures_reference} |")
(HERE / "summary.json").write_text(json.dumps(out, indent=1) + "\n", encoding="utf-8", newline="\n")
