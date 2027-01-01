"""Command line.

    qecref certify  MODEL.dem EVENTS -o certificates.csv      the most likely decision of every shot, with proof where possible
    qecref compare  certificates.csv NAME=PREDICTIONS ...     how far decoders are from it
    qecref decode   MODEL.dem EVENTS -o predictions.01        the fast decoder, without proof
    qecref demo                                               a small simulated example of all of this
"""
import argparse
import json
import sys
import time
from pathlib import Path

import numpy as np
import stim

from . import Certificates, ErrorModel, FastDecoder, Reference, __version__, compare, wrong_shots
from .native import VARIANT
from .reference import EFFORT, FAST, write_head, write_row

FORMATS = ("01", "b8", "r8", "ptb64", "hits", "dets", "npy")


def read(path, bits, observables=False, form=None):
    """Shots x bits. The format is the ending of the file name unless it is given."""
    form = form or Path(path).suffix[1:]
    if form == "npy":
        x = np.load(path)
        return x[:, None] if x.ndim == 1 and bits == 1 else x
    if form not in FORMATS:
        raise ValueError(f"{path}: unknown format, use --format with one of {', '.join(FORMATS)}")
    return stim.read_shot_data_file(path=str(path), format=form, **{"num_observables" if observables else "num_detectors": bits})


def chosen(text, n):
    """'100', '100:200' or a file with one shot number per line."""
    if text is None:
        return np.arange(n)
    if Path(text).is_file():
        shots = np.loadtxt(text, dtype=np.int64, ndmin=1)
    else:
        a, colon, b = text.partition(":")
        shots = np.arange(int(a or 0), int(b or n)) if colon else np.arange(int(a))
    if len(shots) and not (0 <= shots.min() and shots.max() < n):
        raise ValueError(f"the file has only {n} shots")
    return shots


def run_certify(o):
    reference = Reference(o.model, o.observable)
    events = read(o.events, reference.model.num_detectors, form=o.format)
    shots, about, done = chosen(o.shots, len(events)), reference.about(o.effort), None
    print(f"{reference.model.num_detectors} detectors, {len(reference.model.probability)} mechanisms, at most {reference.model.open_detectors} "
          f"detectors open, {len(shots)} shots, program variant {VARIANT}", file=sys.stderr)
    if Path(o.output).exists():
        if not o.resume:
            raise ValueError(f"{o.output} exists: use --resume to go on with it, or choose another name")
        done = Certificates.load(o.output)
        if done.about != {k: str(v) for k, v in about.items()} or not np.array_equal(done.shot, shots[:len(done)]):
            raise ValueError(f"{o.output} belongs to another model, another choice of shots or another setting")
    begin, last, count = time.time(), 0.0, dict(certified=0, open=0, impossible=0)
    with open(o.output, "w", newline="", encoding="utf-8") as f:
        write_head(f, about)
        for row in done.rows() if done else ():
            write_row(f, row)
            count[row[1]] += 1
        rest = shots[len(done) if done else 0:]
        for i, row in enumerate(reference.stream(events[rest], rest, o.effort, o.jobs), 1):
            write_row(f, row)
            f.flush()
            count[row[1]] += 1
            if time.time() - last > 5 or i == len(rest):
                last = time.time()
                print(f"\r{i} of {len(rest)}, {count['certified']} certified, {count['open']} open, {last - begin:.0f} s ", end="", file=sys.stderr, flush=True)
    print(f"\ncertified {count['certified']}, open {count['open']}, impossible {count['impossible']}, written to {o.output}", file=sys.stderr)


def run_compare(o):
    c = Certificates.load(o.certificates)
    observables, k = int(c.about["observables"]), int(c.about["observable"])

    def column(path):
        x = read(path, observables, observables=True, form=o.format)
        if x.ndim != 2 or x.shape[1] != observables:
            raise ValueError(f"{path}: {observables} observables per shot are needed, the file has the shape {x.shape}")
        if len(c) and c.shot.max() >= len(x):
            raise ValueError(f"{path} has only {len(x)} shots; the certificates go up to shot {c.shot.max()}")
        return x[c.shot, k].astype(np.uint8)
    actual, results = column(o.actual) if o.actual else None, {}
    for item in o.predictions:
        name, equals, path = item.partition("=")
        if not equals:
            name, path = Path(item).stem, item
        predictions = column(path)
        r = compare(c, predictions, actual)
        results[name] = r.as_dict()
        print(f"{name}\n{r}")
        bad, sure = wrong_shots(c, predictions)
        if len(bad) and o.list:
            print("proven not optimal, shot (probability of the other class at least)")
            print("  " + ", ".join(f"{s} ({p:.4f})" for s, p in zip(bad[:o.list], sure)) + (" ..." if len(bad) > o.list else ""))
        print()
    if o.json:
        Path(o.json).write_text(json.dumps(results, indent=1) + "\n", encoding="utf-8")


def run_decode(o):
    decoder = FastDecoder(o.model, o.observable, o.setting)
    if decoder.model.num_observables > 1:
        print("the output has one column, for the chosen observable", file=sys.stderr)
    events = read(o.events, decoder.model.num_detectors, form=o.format)
    begin = time.time()
    flips, p1 = decoder.decode(events, o.jobs)
    print(f"{len(events)} shots in {time.time() - begin:.2f} s", file=sys.stderr)
    form = Path(o.output).suffix[1:]
    if form == "npy":
        np.save(o.output, flips)
    elif form == "csv":
        Path(o.output).write_text("shot,decision,p1_estimate\n" + "".join(f"{i},{d},{p:.6g}\n" for i, (d, p) in enumerate(zip(flips, p1))), encoding="utf-8")
    elif form in ("01", "b8"):
        stim.write_shot_data_file(data=flips[:, None].astype(bool), path=o.output, format=form, num_observables=1)
    else:
        raise ValueError("the output must end in .01, .b8, .npy or .csv")


def run_demo(o):
    circuit = stim.Circuit.generated("surface_code:rotated_memory_z", distance=3, rounds=3, after_clifford_depolarization=.01,
                                     before_measure_flip_probability=.01, after_reset_flip_probability=.01)
    model = ErrorModel(circuit.detector_error_model())
    events, actual = circuit.compile_detector_sampler(seed=1).sample(1000, separate_observables=True)
    print("Simulated surface code, distance 3, 3 rounds, noise 1 %, 1,000 shots.\n")
    c = Reference(model).certify(events)
    for name, d in (("fast decoder", FastDecoder(model).decode(events)[0]), ("a decoder that always says 'no flip'", np.zeros(len(events), int))):
        print(f"{name}\n{compare(c, d, actual[:, 0])}\n")


def main(arguments=None):
    p = argparse.ArgumentParser(prog="qecref", description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--version", action="version", version=f"qecref {__version__} ({VARIANT})")
    sub = p.add_subparsers(dest="command", required=True)

    def command(name, run, text):
        q = sub.add_parser(name, help=text, description=text)
        q.set_defaults(run=run)
        return q
    a = command("certify", run_certify, "find and prove the most likely decision of every shot")
    b = command("decode", run_decode, "decode with the fast decoder")
    for q in (a, b):
        q.add_argument("model", help="detector error model in Stim's format")
        q.add_argument("events", help=f"detection events, format by ending: {', '.join(FORMATS)}")
        q.add_argument("-o", "--output", required=True)
        q.add_argument("--observable", type=int, help="needed if the model has several")
        q.add_argument("--format", choices=FORMATS, help="of the events")
        q.add_argument("-j", "--jobs", type=int, help="shots at the same time, default: number of processors")
    a.add_argument("--shots", help="'100' for the first 100, '100:200', or a file with shot numbers")
    a.add_argument("--effort", choices=EFFORT, default="thorough", help="how long to try before a shot is left open")
    a.add_argument("--resume", action="store_true", help="go on with an unfinished output file")
    b.add_argument("--setting", choices=FAST, default="accurate")
    c = command("compare", run_compare, "compare predictions with the certified decisions")
    c.add_argument("certificates")
    c.add_argument("predictions", nargs="+", metavar="NAME=FILE", help="predicted flips of all shots of the events file")
    c.add_argument("--actual", help="true flips of all shots of the events file")
    c.add_argument("--format", choices=FORMATS, help="of predictions and true flips")
    c.add_argument("--json", help="also write the results to this file")
    c.add_argument("--list", type=int, default=10, help="how many shots with a proven wrong choice to list")
    command("demo", run_demo, "a small simulated example")
    o = p.parse_args(arguments)
    if getattr(o, "jobs", None) is not None and o.jobs < 1:
        p.error("--jobs must be at least 1")
    try:
        o.run(o)
    except (ValueError, OSError, RuntimeError) as e:
        sys.exit(f"qecref: {e}")
