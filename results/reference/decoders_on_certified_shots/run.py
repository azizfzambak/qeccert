"""One decoder on the certified shots.   python run.py DATASET OUTPUT_FOLDER tesseract_short|tesseract_long|guided_whole|guided_css|frontier

Writes OUTPUT_FOLDER/SET.npz per set: pred, flag (1: low confidence, not converged or no path), seconds. Finished sets are skipped.
Needs tesseract_run.py, guided_run.py, frontier_run.py and google_run.py of ../decoder-switch-trial on PYTHONPATH, and the decoders.
"""
import sys
import time
from multiprocessing import Pool
from pathlib import Path

import numpy as np
import stim

BLOCK = 50


def tesseract(dem, beam, orders, limit):
    from tesseract_decoder import tesseract as t, utils
    from tesseract_run import merged
    d = t.TesseractDecoder(t.TesseractConfig(merged(dem), det_beam=beam, beam_climbing=True, no_revisit_dets=True, pqlimit=limit,
                                             num_det_orders=orders, det_order_method=utils.DetectorOrderMethod.Index))
    return lambda x: (int(d.decode(x.astype(bool))[0]), int(d.low_confidence_flag))


def guided(dem, whole):
    from guided_frontier import FrontierDecoder
    from tesseract_run import merged
    dem = merged(dem)
    d = FrontierDecoder.from_dem(dem, is_target_det=np.ones(dem.num_detectors, bool) if whole else None)

    def one(x):
        pred, converged = d.decode_batch(x[None].astype(np.uint8), use_complementary=not whole)[:2]
        return int(np.asarray(pred).reshape(-1)[0]), int(not np.asarray(converged).reshape(-1)[0])
    return one


def frontier(dem):
    import frontier_run as f
    model = f.frontier_model(dem)

    def one(x):
        r = f.decode_frontier_committee(model, sum(1 << int(i) for i in np.flatnonzero(x)), K=4096, Delta=12, _engine="native_binary")
        return (0, 1) if r.logical_hat is None else (int(r.logical_hat), 0)
    return one


MAKE = {"tesseract_short": lambda m: tesseract(m, 15, 16, 200000), "tesseract_long": lambda m: tesseract(m, 20, 21, 1000000),
        "guided_whole": lambda m: guided(m, True), "guided_css": lambda m: guided(m, False), "frontier": frontier}


def start(name, path):
    global DECODE
    DECODE = MAKE[name](stim.DetectorErrorModel.from_file(path))


def work(rows):
    out = []
    for x in rows:
        clock = time.process_time()
        out.append((*DECODE(x), time.process_time() - clock))
    return out


if __name__ == "__main__":
    data, output, name = Path(sys.argv[1]), Path(sys.argv[2]), sys.argv[3]
    output.mkdir(parents=True, exist_ok=True)
    for e in sorted(data.glob("d[57]_*")):
        target = output / f"{e.name}.npz"
        if target.exists():
            continue
        n = stim.DetectorErrorModel.from_file(str(e / "model.dem")).num_detectors
        x = stim.read_shot_data_file(path=str(e / "detection_events.b8"), format="b8", num_detectors=n)
        with Pool(4, start, [name, str(e / "model.dem")]) as pool:
            rows = np.array(sum(pool.map(work, [x[i:i + BLOCK] for i in range(0, len(x), BLOCK)], chunksize=1), []))
        np.savez(target, pred=rows[:, 0].astype(np.int8), flag=rows[:, 1].astype(np.int8), seconds=rows[:, 2])
        print(name, e.name, f"{1000 * rows[:, 2].mean():.0f} ms per shot, flags {int(rows[:, 1].sum())}", flush=True)
