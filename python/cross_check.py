"""Do the two generators lead to the same counts? Compares results of hardware2024.py (certifier/certify) and google2024.py (PyMatching's
duals) for the experiments that both cover with the same number of shots.

    python cross_check.py OUT.json RAW_CERTIFY RAW_DUALS
"""
import json
import sys
from pathlib import Path


def main(out_file, first, second):
    pairs, shots, differ = 0, 0, 0
    for f in sorted(Path(first).glob("*.json")):
        a = json.loads(f.read_text(encoding="utf-8"))
        g = Path(second) / f"{a['experiment'].replace('/', '_')}_{a['prior']}.json"
        b = json.loads(g.read_text(encoding="utf-8")) if g.exists() else None
        if not b or a["shots"] != b["shots"]:
            continue
        pairs += 1
        shots += a["shots"]
        names = list(zip(("wrong_real", "open", "logical_errors", "logical_errors_in_wrong"), ("wrong", "open", "logical_errors", "logical_errors_in_wrong")))
        differ += any(a["decoders"][d][x] != r[y] for d, r in b["decoders"].items() if d in a["decoders"] for x, y in names)
    res = dict(what="same shots certified by certify (hardware2024.py) and from PyMatching's duals (google2024.py): counts per decoder compared",
               experiments=pairs, shots=shots, experiments_with_a_difference=differ)
    Path(out_file).write_text(json.dumps(res, indent=1), encoding="utf-8", newline="\n")
    print(res)


if __name__ == "__main__":
    main(*sys.argv[1:])
