"""Makes the data set from Google's: a random choice of shots, their predictions, and the certificates.

    python build.py GOOGLE OUTPUT

GOOGLE is the unpacked folder google_105Q_surface_code_d3_d5_d7 of doi:10.5281/zenodo.13273331. Needs qecref and PyMatching 2.4.0.
Can be stopped and started again. The certificates of the d=7 sets take about 20 processor minutes per 100 shots.
"""
import hashlib
import subprocess
import sys
from pathlib import Path

import numpy as np
import pymatching
import stim

from qecref import FastDecoder

SETS = [(patch, basis, 10) for patch in ("d5_at_q4_7", "d5_at_q6_5", "d5_at_q6_9", "d5_at_q8_7", "d7_at_q6_7") for basis in "XZ"]
SHOTS, SEED = 1000, 11
GOOGLE_DECODERS = ("correlated_matching", "harmony", "libra")


def cut(source, target):
    results = {name: source / f"decoding_results/{name}_decoder_with_rl_optimized_prior" for name in GOOGLE_DECODERS}
    texts = {(folder / "error_model.dem").read_bytes() for folder in results.values()}
    assert len(texts) == 1, "Google's three decoders used the same error model"
    target.mkdir(parents=True, exist_ok=True)
    (target / "model.dem").write_bytes(texts.pop())
    dem = stim.DetectorErrorModel.from_file(str(target / "model.dem"))
    events = stim.read_shot_data_file(path=str(source / "detection_events.b8"), format="b8", num_detectors=dem.num_detectors)
    shots = np.random.default_rng(SEED).choice(len(events), SHOTS, replace=False)
    np.savetxt(target / "google_shot_numbers.txt", shots, fmt="%d")
    events = events[shots]
    stim.write_shot_data_file(data=events, path=str(target / "detection_events.b8"), format="b8", num_detectors=dem.num_detectors)

    def write(name, flips):
        stim.write_shot_data_file(data=np.asarray(flips, bool).reshape(-1, 1), path=str(target / name), format="b8", num_observables=1)

    def google(path):
        return stim.read_shot_data_file(path=str(path), format="b8", num_observables=1)[shots]
    write("obs_flips_actual.b8", google(source / "obs_flips_actual.b8"))
    for name, folder in results.items():
        write(f"predicted_google_{name}.b8", google(folder / "obs_flips_predicted.b8"))
    write("predicted_pymatching.b8", pymatching.Matching.from_detector_error_model(dem).decode_batch(events))
    for setting in ("main", "accurate"):
        write(f"predicted_qecref_{setting}.b8", FastDecoder(dem, setting=setting).decode(events)[0])


if __name__ == "__main__":
    google, output = map(Path, sys.argv[1:])
    for patch, basis, rounds in SETS:
        folder = output / f"{patch}_{basis}_r{rounds}"
        cut(google / patch / basis / f"r{rounds}", folder)
        print(folder.name, flush=True)
        subprocess.run([sys.executable, "-m", "qecref", "certify", folder / "model.dem", folder / "detection_events.b8",
                        "-o", folder / "certificates.csv", "--resume"], check=True)
    files = sorted(f for f in output.glob("*/*") if f.is_file())
    (output / "SHA256SUMS").write_text("".join(f"{hashlib.sha256(f.read_bytes()).hexdigest()}  {f.relative_to(output).as_posix()}\n" for f in files))
