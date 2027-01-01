"""python run.py GOOGLE DATASET OUT PART   proven limits for all odd-numbered shots; can be stopped and started again"""
import sys
from pathlib import Path
import numpy as np, stim
from qecref import Reference
google, data, out = map(Path, sys.argv[1:4]); part, parts = map(int, sys.argv[4].split("/"))
A, B, C = [[15, 1, 10000, 1e-7, 1]], [[17, 1, 30000, 1e-8, 1]], 500
def limit(c, d): return np.where(d == 1, 1 - c.p1_low, c.p1_high), np.where(d == 1, 1 - c.p1_high, c.p1_low)
jobs = [(k, e) for k in range(0, 25000, C) for e in sorted(data.glob("d5_*_r10"))]
have = {}
for k, e in jobs[part::parts]:
    f = out / f"{e.name}.{k:05d}.npz"
    if f.exists(): continue
    if e.name not in have:
        src = google / e.name[:-6] / e.name[-5] / "r10"; ref = Reference(e / "model.dem")
        have[e.name] = (ref, stim.read_shot_data_file(path=str(src / "detection_events.b8"), format="b8", num_detectors=ref.model.num_detectors),
                        stim.read_shot_data_file(path=str(src / "obs_flips_actual.b8"), format="b8", num_observables=1)[:, 0])
    ref, ev, ob = have[e.name]
    s = np.arange(2 * k + 1, 2 * (k + C), 2)
    a = ref.certify(ev[s], s, effort=A, jobs=1); d = np.asarray(a.decision).astype(int)
    u, l = limit(a, d); z = np.stack([a.mass_0, a.mass_1], 1); q = z[np.arange(C), 1 - d] / z.sum(1)
    cert = np.asarray(a.certified).copy(); t = a.seconds.sum(); r = np.flatnonzero(u - q > 5e-3)
    if len(r):
        b = ref.certify(ev[s[r]], s[r], effort=B, jobs=1); u2, l2 = limit(b, d[r]); t += b.seconds.sum()
        u[r], l[r] = np.minimum(u[r], u2), np.maximum(l[r], l2); cert[r] |= np.asarray(b.certified) & (np.asarray(b.decision) == d[r])
        z = np.stack([b.mass_0, b.mass_1], 1); q[r] = z[np.arange(len(r)), 1 - d[r]] / z.sum(1)
    tmp = f.with_suffix(".tmp.npz")
    np.savez_compressed(tmp, shot=s, decision=d, actual=ob[s].astype(int), upper=u, lower=l, kept=q, certified=cert, again=len(r), seconds=t); tmp.rename(f)
    print(e.name, k, len(r), int((d != ob[s]).sum()), round(float(u.sum()), 2), round(t), flush=True)
