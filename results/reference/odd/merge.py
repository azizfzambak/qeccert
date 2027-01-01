"""python merge.py OUT   collects the chunks of run.py into one file per experiment; numbers keep all digits"""
import csv, gzip, io, sys
from pathlib import Path
import numpy as np
for n in sorted({f.name.split(".")[0] for f in Path(sys.argv[1]).glob("d5*.npz")}):
    z = [np.load(f) for f in sorted(Path(sys.argv[1]).glob(n + ".[0-9]*[0-9].npz"))]
    col = {k: np.concatenate([x[k] for x in z]) for k in ("shot", "decision", "actual", "certified", "lower", "upper", "kept")}
    s = io.StringIO(); w = csv.writer(s, lineterminator="\n"); w.writerow(col)
    for r in zip(*col.values()): w.writerow([*map(int, r[:4]), *(repr(float(x)) for x in r[4:])])
    with open(f"{n}.csv.gz", "wb") as f, gzip.GzipFile(fileobj=f, mode="wb", mtime=0) as g: g.write(s.getvalue().encode())
    print(n, len(col["shot"]), "core hours %.2f" % (sum(float(x["seconds"]) for x in z) / 3600), "again", sum(int(x["again"]) for x in z))
