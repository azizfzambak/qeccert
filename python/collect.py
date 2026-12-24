"""Condense raw outputs into the files that paper/tables.py reads.

    python collect.py ibm OUT.json RAW_DIR          per-chain results of ibm_repetition.py, without the lists that the paper does not use
    python collect.py google2024 OUT.json RAW_DIR   all outputs of google2024.py in one file
    python collect.py nighthawk OUT.json RAW_DIR    outputs of hardware_other.py
    python collect.py scan OUT.json RAW_DIR         comparison of PyMatching and Fusion Blossom from hardware2024.py
    python collect.py colour OUT.json RAW_DIR       hyper_audit.py; per decoder the wrong predictions, with the prior of the reference if there is one
"""
import json
import sys
from pathlib import Path

KEEP = ("state", "shots", "syndromes", "detectors", "mechanisms", "parallel_edges", "fired_fraction", "fired_fraction_model", "tight",
        "pymatching", "tools_differ", "logical_errors", "previous", "all", "skipped")


def scan(r):
    x = r["exact_tools"]
    margins = [v[k][1] for v in x.get("verdicts", []) for k in v if k != "shot"] + [v["proven_margin"] for v in r.get("disputed_fine", [])]
    return dict(experiment=r["experiment"], prior=r["prior"], scanned=x["shots"], differ=x["in_sample"] + x["beyond_sample"], looked_at_again=len(r.get("disputed_fine", [])),
                proven_at_fine_step=sum(m is not None for m in margins), largest_margin=max((m for m in margins if m is not None), default=None),
                shots=r["shots"], certificates=r["certificates"], tight=r["tight"], wrong=sum(r["decoders"][k]["wrong_real"] for k in x["logical_errors"]))


def colour(r):
    prior = r["prior"].removeprefix("simplex_decoder_with_").removesuffix("_prior")
    pick = lambda name: next((v for k, v in r["decoders"].items() if k.startswith(name) and prior in k), None) or next((v for k, v in r["decoders"].items() if k.startswith(name)), None)
    parts = r["experiment"].split("/")
    return {k: v for k, v in r.items() if k not in ("decoders", "prior")} | dict(
        d=int(parts[1][1]), rounds=int(parts[3][1:]), prior=prior, decoders={k: pick(k) for k in ("simplex", "chromobius", "neural")})


def main(kind, out_file, raw):
    files = sorted(Path(raw).glob("*.json"))
    rows = [json.loads(f.read_text(encoding="utf-8")) for f in files]
    if kind == "ibm":
        rows = [{**{k: r[k] for k in ("job", "device", "d", "rounds", "basis", "snapshot")},
                 "chains": [{k: c[k] for k in KEEP if k in c} for c in r["chains"]]} for r in rows]
    if kind == "nighthawk":
        rows = [x for r in rows for x in r]
    if kind in ("scan", "colour"):
        rows = [dict(scan=scan, colour=colour)[kind](r) for r in rows]
    Path(out_file).write_text("[\n" + ",\n".join(json.dumps(r, separators=(",", ":")) for r in rows) + "\n]\n", encoding="utf-8", newline="\n")
    print(len(rows), "files", Path(out_file).stat().st_size, "bytes")


if __name__ == "__main__":
    main(*sys.argv[1:])
