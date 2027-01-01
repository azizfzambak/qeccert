"""python run.py DATASET OUT   tighter enclosures for the d=5 shots; can be stopped and started again"""
import sys
from pathlib import Path
import numpy as np, stim
from qecref import Certificates, Reference
data, out = map(Path, sys.argv[1:3])
A, B = [[15, 1, 10000, 1e-7, 1]], [[17, 1, 30000, 1e-8, 1]]

def q_high(c, d):
    return np.where(d == 1, 1 - c.p1_low, c.p1_high)

def q_kept(c, d):
    z = np.stack([c.mass_0, c.mass_1], 1); i = np.arange(len(d))
    return z[i, 1 - d] / z.sum(1)

for e in sorted(data.glob("d5_*")):
    old = Certificates.load(e / "certificates.csv"); d = old.decision.astype(int)
    r = Reference(e / "model.dem")
    ev = stim.read_shot_data_file(path=str(e / "detection_events.b8"), format="b8", num_detectors=r.model.num_detectors)
    f = out / f"{e.name}.first.csv"
    if not f.exists():
        r.certify(ev, effort=A).save(f)
    c = Certificates.load(f)
    q = np.minimum(q_high(c, d), q_high(old, d))
    again = np.flatnonzero(q - q_kept(c, d) > 1e-3)
    g = out / f"{e.name}.second.csv"
    if not g.exists():
        r.certify(ev[again], again, effort=B).save(g)
    c2 = Certificates.load(g)
    q[c2.shot] = np.minimum(q[c2.shot], q_high(c2, d[c2.shot]))
    print(e.name, len(again), "first", c.seconds.sum().round(), "s, second", c2.seconds.sum().round(), "s, sum q", q.sum().round(3), flush=True)
