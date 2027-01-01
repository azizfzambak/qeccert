"""python steps_table.py FOLDER...   sums over the experiments of one distance; see README.md in this folder"""
import json
import sys
from collections import defaultdict
from pathlib import Path

import numpy as np

for folder in sys.argv[1:]:
    g = defaultdict(list)
    for f in sorted(Path(folder).glob("*.json")):
        g[f.name[:2]].append(json.loads(f.read_text()))
    for d, v in g.items():
        rows = {k: {q: sum(x["rows"][k].get(q, 0) for x in v) for q in ("real", "own", "by_Q")} for k in v[0]["rows"]}
        base = rows["floor and noisy detectors"]
        print(f"\n{folder} {d}: {len(v)} experiments, {sum(x['shots'] for x in v)} shots; mean logical sign of the shots {np.mean([x['sign'] for x in v]):.3f}")
        for k, r in rows.items():
            text = f"  {k:34s} shots decoded {r['real']:6d} | own samples {r['own']:6d} | sign {np.mean([x['rows'][k]['sign'] for x in v]):.3f}"
            if r["by_Q"]:
                more, gap = r["by_Q"] - base["own"], base["real"] - base["own"]
                text += f" | decoded with the model before {r['by_Q']}: adds {more} +- {np.sqrt(r['by_Q'] + base['own']):.0f}; gap {gap} | patterns {np.mean([x['found'][k.split(', ')[1].split()[0]] for x in v]):.0f}"
            print(text)
