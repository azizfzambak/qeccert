"""Why some published predictions are not minimum-weight: replay them with the PyMatching release of that time.

    python legacy_matching.py export DATA EXPERIMENT TMP       in the project's environment
    python legacy_matching.py replay TMP OUT.json              in an environment with Python 3.10 and pymatching==0.7.0

PyMatching 0.x matched each fired detector only to its `num_neighbours` nearest ones, 30 by default.
"""
import json
import sys
from pathlib import Path

import numpy as np


def export(data, name, tmp):
    import stim
    import qectool as q
    e, tmp = Path(data) / name, Path(tmp)
    dem = stim.DetectorErrorModel.from_file(str(e / "circuit_detector_error_model.dem"))
    model = q.graphlike(dem, "0.000001")
    dets = stim.read_shot_data_file(path=str(e / "detection_events.b8"), format="b8", num_detectors=dem.num_detectors)
    pred = np.loadtxt(e / "obs_flips_predicted_by_pymatching.01", dtype=int)
    tmp.mkdir(parents=True, exist_ok=True)
    np.savez(tmp / "shots.npz", dets=dets, pred=pred)
    (tmp / "graph.json").write_text(json.dumps(dict(experiment=name, edges=[
        [e.dets, e.obs, e.weight / 2e6] for e in model.mechs])), encoding="utf-8", newline="\n")


def replay(tmp, out):
    import pymatching
    z, info = np.load(Path(tmp) / "shots.npz"), json.loads((Path(tmp) / "graph.json").read_text(encoding="utf-8"))
    dets, pred = z["dets"].astype(np.uint8), z["pred"]
    b = dets.shape[1]
    g = pymatching.Matching()
    for d, o, w in info["edges"]:
        g.add_edge(d[0], d[1] if len(d) == 2 else b, fault_ids=set(o), weight=w)
    g.set_boundary_nodes({b})
    res = dict(experiment=info["experiment"], shots=len(pred))
    for k in (30, None):
        r = np.array([g.decode(x, num_neighbours=k)[0] for x in dets])
        res["differs_exact" if k is None else "differs_local_30"] = int((r != pred).sum())
    Path(out).write_text(json.dumps(res, indent=1), encoding="utf-8", newline="\n")
    print(json.dumps(res))


if __name__ == "__main__":
    {"export": export, "replay": replay}[sys.argv[1]](*sys.argv[2:])
