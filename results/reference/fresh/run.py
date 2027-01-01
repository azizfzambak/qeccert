"""python run.py GOOGLE DATASET OUT PART   certificates for fresh shots; can be stopped and started again"""
import sys
from pathlib import Path
import numpy as np, stim
from qecref import Certificates, Reference
google, data, out = map(Path, sys.argv[1:4]); part, parts = map(int, sys.argv[4].split("/"))
A, B = [[15, 1, 10000, 1e-7, 1]], [[17, 1, 30000, 1e-8, 1]]
CHUNK = 250

def high(c, d): return np.where(d == 1, 1 - c.p1_low, c.p1_high)
def kept(c, d):
    z = np.stack([c.mass_0, c.mass_1], 1); return z[np.arange(len(d)), 1 - d] / z.sum(1)

jobs = []
for e in sorted(data.glob("d*_r10")):
    patch, basis = e.name[:-6], e.name[-5]
    n = 250 if e.name[1] == "7" else 2000
    jobs += [(e, patch, basis, n, k) for k in range(0, n, CHUNK)]
jobs.sort(key=lambda j: (j[4], j[0].name))
for e, patch, basis, n, k in jobs[part::parts]:
    src = google / patch / basis / "r10"
    ref = Reference(e / "model.dem")
    nd = ref.model.num_detectors
    ev = stim.read_shot_data_file(path=str(src / "detection_events.b8"), format="b8", num_detectors=nd)
    ob = stim.read_shot_data_file(path=str(src / "obs_flips_actual.b8"), format="b8", num_observables=1)[:, 0]
    old = np.loadtxt(e / "google_shot_numbers.txt", dtype=int)
    assert (stim.read_shot_data_file(path=str(e / "detection_events.b8"), format="b8", num_detectors=nd) == ev[old]).all()
    rest = np.setdiff1d(np.arange(len(ev)), old)
    shots = np.random.default_rng(20261230).choice(rest, n, replace=False)[k:k + CHUNK]
    f = out / f"{e.name}.{k:04d}"
    if Path(f"{f}.done").exists(): continue
    c0 = ref.certify(ev[shots], shots, jobs=1); c0.save(f"{f}.default.csv"); d = c0.decision.astype(int)
    line = [e.name, k, "certified", int((np.asarray(c0.status) == "certified").sum())]
    np.savetxt(f"{f}.outcome.txt", np.stack([shots, ob[shots].astype(int)], 1), fmt="%d")
    if e.name[1] == "5":
        c = ref.certify(ev[shots], shots, effort=A, jobs=1); c.save(f"{f}.first.csv")
        q = np.minimum(high(c, d), high(c0, d)); again = np.flatnonzero(q - kept(c, d) > 1e-3)
        if len(again): c2 = ref.certify(ev[shots[again]], shots[again], effort=B, jobs=1); c2.save(f"{f}.second.csv")
        line += ["again", len(again)]
    Path(f"{f}.done").touch(); print(*line, flush=True)
