"""Audit and robust verdicts on IBM repetition-code experiments, with error models built here from the published calibration data.

    python ibm_repetition.py DATA JOB OUT.json

DATA is the directory of doi:10.5281/zenodo.20768087 (CC BY 4.0), JOB a directory in it such as ibm_fez/d11_r11/job_1. The data
contain circuits, bit strings and a calibration snapshot, but no error model. This script makes one for every chain of qubits
(`noisy`). It is our model: every verdict is relative to it.

Robust verdicts use boxes that calibration drift spans: `previous` contains the models from the snapshot of the experiment and from
the one before it on the same device, `all` those from every snapshot of the device in the data.

The ordinary audit uses all shots, the robust one the first ROBUST shots of every chain and state. Shots with equal syndromes are certified once and counted with their number.
"""
import json
import math
import re
import sys
from datetime import datetime
from importlib.metadata import version
from pathlib import Path

import numpy as np
import pymatching
import stim

import qectool as q
from hardware2024 import STEP, certify, fusion
from robust import verdicts

ROBUST = 500
FLOOR = 1e-6        # smallest probability, so that all snapshots give the same list of mechanisms
OP = re.compile(r"(?:(\w+)\[(\d+)\] = )?(rz\(-?pi/2\)|sx|x|cz|reset|measure) \$(\d+)(?:, \$(\d+))?;")


def calibration(path):
    c = json.loads(path.read_text(encoding="utf-8"))
    val = lambda ps, n: next((p["value"] for p in ps if p["name"] == n), None)
    err, length = {}, {}
    for g in c["gates"]:
        key = (g["gate"], *g["qubits"])
        err[key], length[key] = val(g["parameters"], "gate_error"), val(g["parameters"], "gate_length")
    qubits = [{n: val(ps, n) for n in ("T1", "T2", "readout_error")} for ps in c["qubits"]]
    usual = float(np.median([val(ps, "readout_length") for ps in c["qubits"]]))         # where the length of a measurement is missing
    for n in ("T1", "T2", "readout_error"):         # median of the device where a value is missing
        middle = float(np.median([k[n] for k in qubits if k[n] and k[n] == k[n]]))
        for k in qubits:
            k[n] = k[n] if k[n] and k[n] == k[n] else middle
    return dict(err=err, length=length, usual=usual, qubits=qubits, date=datetime.fromisoformat(c["last_update_date"]))


def chain_ops(qasm, chain):
    """Operations on the qubits of one chain, in file order. The qubits are those that are measured into its registers; the numbers
    in the register names are not always the ones that the transpiled circuit uses."""
    regs = {f"c_syndrome_{chain}", f"c_data_{chain}"}
    lines = qasm.splitlines()
    qubits = {int(m[4]) for m in map(OP.fullmatch, lines) if m and m[1] in regs}
    ops = []
    for line in lines:
        m = OP.fullmatch(line)
        if not m:
            if line and not re.match(r"OPENQASM|include|bit\[", line):
                raise ValueError(f"unknown line {line!r}")
            continue
        reg, bit, name, a, b = m.groups()
        t = [int(x) for x in (a, b) if x is not None]
        if set(t) & qubits:
            if not set(t) <= qubits or (reg and reg not in regs):
                raise ValueError("chains are not independent")
            ops.append((name, t, (reg.split("_")[1], int(bit)) if reg else None))
    return ops


def noisy(ops, cal, d, rounds):
    """Stim circuit with noise from one calibration snapshot.

    One- and two-qubit gates: depolarising noise with the reported average gate error (rz is virtual and noiseless). Measurement and
    reset: flip with the reported assignment error. Data qubits that wait while ancillas are measured and reset: Pauli-twirled
    relaxation with T1 and T2. Missing readout values are replaced by the median of the device; a chain with a gate that is reported
    as unusable is refused. No crosstalk, leakage or drift within an experiment.
    """
    qs = sorted({x for _, t, _ in ops for x in t})
    at = lambda p: min(max(p, FLOOR), 0.4999)

    def get(table, *key):
        v = table.get(key, table.get((key[0], *key[:0:-1])))
        if v is None:
            raise ValueError(f"no calibration for {key}")
        if table is cal["err"] and v >= 0.3:
            raise ValueError(f"gate {key} reported as unusable")
        return v

    ancillas = sorted({t[0] for n, t, m in ops if n == "measure" and m[0] == "syndrome"})
    data = [x for x in qs if x not in ancillas]
    wait = max(cal["length"].get(("measure", a), cal["usual"]) + cal["length"].get(("reset", a), cal["usual"]) for a in ancillas) / 1000    # microseconds
    c, record, resets = stim.Circuit(), [], 0
    for name, t, m in ops:
        if name.startswith("rz"):
            c.append("S_DAG" if "-" in name else "S", t)
        elif name in ("sx", "x"):
            c.append("SQRT_X" if name == "sx" else "X", t)
            c.append("DEPOLARIZE1", t, at(1.5 * get(cal["err"], name, *t)))
        elif name == "cz":
            c.append("CZ", t)
            c.append("DEPOLARIZE2", t, at(1.25 * get(cal["err"], "cz", *t)))
        elif name == "measure":
            c.append("M", t, at(cal["qubits"][t[0]]["readout_error"]))
            record.append(m)
        else:
            c.append("R", t)
            c.append("X_ERROR", t, at(cal["qubits"][t[0]]["readout_error"]))
            resets += 1
            if resets % len(ancillas) == 1 or len(ancillas) == 1:       # once per round
                for x in data:
                    k = cal["qubits"][x]
                    px = (1 - math.exp(-wait / k["T1"])) / 4
                    pz = max((1 - math.exp(-wait / min(k["T2"], 2 * k["T1"]))) / 2 - px, FLOOR)
                    c.append("PAULI_CHANNEL_1", x, (max(px, FLOOR), max(px, FLOOR), pz))
    if resets != (rounds - 1) * len(ancillas):
        raise ValueError("unexpected number of resets")
    pos = {m: i - len(record) for i, m in enumerate(record)}
    rec = lambda kind, i: stim.target_rec(pos[kind, i])
    for r in range(rounds):        # ancillas are reset, so an outcome is the parity itself and a detector is a change of it
        for s in range(d - 1):
            c.append("DETECTOR", [rec("syndrome", r * (d - 1) + s)] + ([rec("syndrome", (r - 1) * (d - 1) + s)] if r else []))
    for s in range(d - 1):
        c.append("DETECTOR", [rec("syndrome", (rounds - 1) * (d - 1) + s), rec("data", s), rec("data", s + 1)])
    c.append("OBSERVABLE_INCLUDE", rec("data", 0), 0)
    return c, record


def chain_row(row, qasm, regs, chain, snaps, own, before, d, rounds):
    """Fill in the results for one chain and one logical state. The two states have different circuits, so their models differ."""
    dates, dems = sorted(snaps), {}
    ops = chain_ops(qasm, chain)
    try:
        c, record = noisy(ops, snaps[own], d, rounds)
    except ValueError as e:
        row["skipped"] = str(e)
        return
    for t in dates:
        try:
            dems[t] = noisy(ops, snaps[t], d, rounds)[0].detector_error_model(decompose_errors=True)
        except ValueError:
            pass
    # The lists hold bit 0 last: only read backwards do the ancillas start quiet and the last round match the data.
    bits = {k: np.array(regs[f"c_{k}_{chain}"], dtype=bool)[:, ::-1] for k in ("data", "syndrome")}
    meas = np.stack([bits[k][:, i] for k, i in record], axis=1)
    dets, act = c.compile_m2d_converter().convert(measurements=meas, separate_observables=True)
    act = act[:, 0].astype(int)
    key, first, inv, n = np.unique(np.packbits(dets, axis=1), axis=0, return_index=True, return_inverse=True, return_counts=True)
    inv = inv.ravel()
    u = dets[first]
    ones = np.bincount(inv, weights=act).astype(int)            # shots of each syndrome whose observable flipped
    errors = lambda p: int(np.where(p == 1, n - ones, ones).sum())
    count = lambda mask: int(n[mask].sum())
    model = q.graphlike(dems[own], STEP)
    expected = dems[own].compile_sampler(seed=1).sample(20000)[0].mean()
    a = pymatching.Matching.from_detector_error_model(dems[own]).decode_batch(u)[:, 0].astype(int)
    b = fusion(model, u)
    kind, margin, tight = certify(model, u, a)
    row |= dict(shots=len(dets), syndromes=len(u), detectors=model.m, mechanisms=len(model.mechs),
                parallel_edges=len(model.mechs) - len({m.dets for m in model.mechs}),
                fired_fraction=round(float(dets.mean()), 5), fired_fraction_model=round(float(expected), 5), tight=int(tight),
                pymatching={k: count(kind == k) for k in ("correct", "wrong", "radius")} | dict(real=count(margin > 0)),
                tools_differ=count(a != b), logical_errors=errors(a), logical_errors_fusion=errors(b))
    part = np.unique(inv[:ROBUST])
    u, a, wrong = u[part], a[part], act[:ROBUST] != a[inv[:ROBUST]]
    m = np.bincount(inv[:ROBUST], minlength=len(n))[part]
    bad = np.bincount(inv[:ROBUST], weights=wrong, minlength=len(n))[part]
    count = lambda mask: int(m[mask].sum())
    for name, ts in (("previous", [own, before]), ("all", [own] + [t for t in dates if t != own])):
        ts = [t for t in dict.fromkeys(ts) if t in dems]
        if len(ts) == 1:
            continue
        lo, hi, scale = q.box([dems[t] for t in ts], STEP)
        v, margin, _ = verdicts(lo, hi, u, a)
        others = np.array([pymatching.Matching.from_detector_error_model(dems[t]).decode_batch(u)[:, 0] for t in ts[1:]])
        flip = (others != a).any(axis=0)
        if (flip & np.isin(v, ("correct",))).any():
            raise SystemExit("a decision proven for the whole box differs between two of its models")
        width = np.array([(y.weight - x.weight) for x, y in zip(lo.mechs, hi.mechs)]) * float(STEP) / 2
        row[name] = dict(shots=int(m.sum()), models=len(ts), days=round((max(ts) - min(ts)).total_seconds() / 86400, 2),
                         width_median=round(float(np.median(width)), 4), width_max=round(float(width.max()), 4),
                         **{k: count(v == k) for k in ("correct", "wrong", "refutable", "undecided")},
                         refutable_only_after_rounding=count((v == "undecided") & (margin < 0)),
                         decision_differs=count(flip), logical_errors=int(wrong.sum()), logical_errors_robust=int(bad[v == "correct"].sum()))


def main(data, job, out_file):
    data, job = Path(data), Path(job)
    info = json.loads((data / job / "info.json").read_text(encoding="utf-8"))
    d, rounds = info["d"], info["rounds"]
    device = job.parts[0]
    snaps = {}
    for f in sorted((data / device).glob("*/job_*/calibration.json")):
        c = calibration(f)
        snaps.setdefault(c["date"], c)
    own = calibration(data / job / "calibration.json")["date"]
    dates = sorted(snaps)
    before = dates[max(dates.index(own) - 1, 0)]
    qasm = [(data / job / f"circuit_state{s}.qasm").read_text(encoding="utf-8") for s in (0, 1)]
    runs = {e["metadata"]["logical_state"]: e["per_shot_cregs"] for e in json.loads((data / job / "bitstrings.json").read_text(encoding="utf-8"))}
    rows = []
    for reg in runs[0]:
        if not reg.startswith("c_data_"):
            continue
        chain = reg[len("c_data_"):]
        for state in (0, 1):
            rows.append(dict(chain=chain, state=state))
            chain_row(rows[-1], qasm[state], runs[state], chain, snaps, own, before, d, rounds)
    Path(out_file).write_text(json.dumps(dict(job=str(job), device=device, d=d, rounds=rounds, basis=info["basis"], snapshot=own.isoformat(),
                                              pymatching=version("pymatching"), step=STEP, chains=rows), indent=1), encoding="utf-8", newline="\n")
    print(json.dumps(rows[0]), flush=True)


if __name__ == "__main__":
    main(*sys.argv[1:])
