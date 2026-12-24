"""Write the paper's tables and numbers from results/ (run: python paper/tables.py [OUT_DIR]).

Statements in the text that say "all", "every" or "none" are asserted here, so that new results cannot silently contradict them.
"""
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
OUT = Path(sys.argv[1]) if len(sys.argv) > 1 else HERE
R = HERE.parent / "results"
load = lambda f: json.loads((R / f).read_text(encoding="utf-8"))
sci = {0.0001: r"$10^{-4}$", 0.001: r"$10^{-3}$", 0.003: r"$3\cdot10^{-3}$"}
num = lambda x: f"{x:,}".replace(",", r"\,")
macro = {}


def table(name, rows):
    (OUT / f"tab_{name}.tex").write_text("".join(" & ".join(map(str, r)) + r" \\" + "\n" for r in rows), encoding="utf-8", newline="\n")


# Simulated shots
T = [load(f"tight/tight_{x}.json") for x in (
    "d3_p0.001", "d3_p0.003", "d3_p0.003_step0.001", "d5_p0.001", "d5_p0.003", "d5_p0.003_step0.001", "d5_p0.003_x",
    "d5_p0.003_r1", "d5_p0.003_r15", "d7_p0.001", "d7_p0.003", "d9_p0.001", "d9_p0.003")]
rows = []
for r in T:
    v = r["verdicts"]
    n = r["shots"]
    assert set(v) <= {"correct", "radius"} and v.get("radius", 0) == r["ties"] and r["false_verdicts"] == 0
    assert r["tight"] == n and r["witness_optimal"] == v["correct"] and r["oracle_disagreements"] == 0
    rows.append([r["d"], sci[r["p"]], r["rounds"], f"${r['basis'].upper()}$", r["step"], f"{100 * r['empty'] / r['sampled']:.1f}",
                 num(v["correct"]), num(v.get("radius", 0)), f"{100 * r['correct_after_rounding'] / n:.3f}",
                 f"{r['fault_size_mean']:.1f}", num(r["logical_errors"])])
table("tight", rows)
macro["TightShots"] = num(sum(r["shots"] for r in T))

# Post-selection
rows = []
for g in range(6):
    row = []
    for d in (3, 5):
        a, b = load(f"tight/tight_d{d}_p0.003.json"), load(f"tight/tight_d{d}_p0.003_step0.001.json")
        for x in (a["postselection"][g]["integer"], a["postselection"][g]["real"], b["postselection"][g]["real"]):
            row += [f"{100 * x['accepted']:.2f}", num(x["errors"])]
    gap = a["postselection"][g]["min_gap"]
    rows.append([f"{gap:g}" if gap else "$>0$", *row])
table("post", rows)
a, b = (load(f"tight/tight_d3_p0.003{x}.json")["postselection"][4] for x in ("", "_step0.001"))
assert a["min_gap"] == 4
macro |= dict(PostInt=f"{100 * a['integer']['accepted']:.2f}", PostFine=f"{100 * b['real']['accepted']:.2f}", PostCoarse=f"{100 * a['real']['accepted']:.2f}",
              PostDiff=f"{100 * (a['integer']['accepted'] - b['real']['accepted']):.1f}")

# Injected faults
f = load("faults_d5_p0.003.json")
names = {"none": "none", "random flip": r"5\,\% of the predictions inverted", "stale weights": r"10\,\% of the weights stale",
         "greedy matching": "greedy instead of optimal matching", "boundary shift": "boundary edges at the wrong detector",
         "observable label": "observable missing on 1 of 4 edges", "certificate of the next shot": "certificate of the next shot",
         "syndrome changed after certification": "syndrome bit changed after certification"}
rows = []
for k, label in names.items():
    c = f["cases"][k]
    b = c["by_class"]
    groups = {"right class": "correct", "other class": "wrong", "tie": "radius"}
    assert c["false_verdicts"] == 0 and set(b) <= set(groups)
    assert all(set(b.get(t, {})) <= {v, "rejected"} for t, v in groups.items())      # in particular: a tie is never correct or wrong
    assert "certif" in k or not any("rejected" in x for x in b.values())
    if k == "certificate of the next shot":
        assert b["right class"]["correct"] == 4 and b["tie"] == {"rejected": 4}
    rows.append([label, *(num(b.get(t, {}).get(x, 0)) for t, v in groups.items() for x in (v, "rejected"))])
table("faults", rows)
macro["FaultShots"] = num(f["shots"])

# Hardware data
H = [json.loads(p.read_text(encoding="utf-8")) for p in sorted((R / "hardware").glob("*.json"))]
C, H = [r for r in H if r["decoder"] != "pymatching"], [r for r in H if r["decoder"] == "pymatching"]
assert len(H) == 130 and len(C) == 2 and all(r["shots"] == 50000 for r in H + C)
assert all(r["tight"] == r["shots"] and set(r["verdicts"]) <= {"correct", "wrong", "radius"} for r in H + C)
assert all(r["wrong_and_differs"] == r["verdicts_real"]["wrong"] for r in H)
key = lambda r: (int(r["experiment"].split("_d")[1][0]), int(r["experiment"].split("_r")[1][:2]))


def hw(label, g):
    n = sum(r["shots"] for r in g)
    s = lambda f: sum(map(f, g))
    return [label, num(n), f"{s(lambda r: r['fired_mean']) / len(g):.1f}", num(s(lambda r: r["verdicts"].get("wrong", 0))),
            num(s(lambda r: r["verdicts_real"]["wrong"])), num(s(lambda r: r["verdicts"].get("radius", 0))),
            f"{100 * s(lambda r: r['verdicts_real']['undecided']) / n:.2f}", num(s(lambda r: r["logical_errors"])),
            num(s(lambda r: r["logical_errors_pymatching_2_4_0"]))]


five = {t: [r for r in H if key(r) == (5, t)] for t in range(1, 26, 2)}
assert all(len(g) == 2 for g in five.values())
three = [r for r in H if key(r)[0] == 3]
table("hw", [hw(t, g) for t, g in five.items()] + [[r"\midrule $d=3$, 1--25", *hw("", three)[1:]]])
real = lambda g: sum(r["verdicts_real"]["wrong"] for r in g)
worst = max(H, key=lambda r: r["verdicts_real"]["wrong"])
assert key(worst) == (5, 25)
macro |= dict(HWexps=len(H), HWshotsM=f"{sum(r['shots'] for r in H) / 1e6:g}", HWwrongReal=num(real(H)),
              HWworstPct=f"{100 * real([worst]) / worst['shots']:.1f}",
              CorrPct=f"{100 * real(C) / 1e5:.1f}", CorrErr=num(sum(r["logical_errors"] for r in C)),
              PymErr=num(sum(r["logical_errors"] for r in five[25])))
macro |= dict(WrongTwentyFive=num(real(five[25])),
              WrongErrPct=f"{100 * sum(r['logical_errors_in_wrong'] for r in five[25]) / real(five[25]):.0f}")
L = [load(f"legacy_b{b}_d5_r25.json") for b in "XZ"]
macro |= dict(LegLocal=num(sum(r["differs_local_30"] for r in L)), LegExact=num(sum(r["differs_exact"] for r in L)))

# Cost
M = {(p, d): load(f"time/time_d{d}_p{p}.json") for p in ("0.0001", "0.001") for d in (3, 5, 7, 9, 11)}
rows, over, worst_ratio = [], [], 0
for (p, d), r in M.items():
    assert set(r["verdicts"]) == {"correct"}
    D, G, K, S = (r[x] for x in ("decode", "generate", "check", "total"))
    q = K["median"] / D["median"], K["mean"] / D["mean"]
    over += [(p, d)] * (q[0] > 100)
    worst_ratio = max(worst_ratio, *q)
    bold = lambda x: (r"\textbf{%.0f}" if x > 100 else "%.0f") % x
    us = lambda x: num(round(x)) if x >= 20 else f"{x:.1f}" if x >= 2 else f"{x:.2f}"
    rows.append([sci[float(p)], d, num(r["shots"]), us(D["median"]), us(D["mean"]), us(G["median"]), us(G["mean"]),
                 us(K["median"]), us(K["mean"]), us(K["p99"]), us(S["median"]), bold(q[0]), bold(q[1])])
rows[5][0] = r"\midrule " + rows[5][0]
table("time", rows)
batch = [r["decode_batch_mean"] / r["decode"]["mean"] for r in M.values()]
macro |= dict(RatioWorst=f"{worst_ratio / 100:.1f}", BatchLo=f"{min(batch):.1f}", BatchHi=f"{max(batch):.1f}",
              CIpct=f"{max(100 * abs(e / r['check']['median'] - 1) for r in M.values() for e in r['check']['ci']):.0f}",
              CheckMax=num(round(max(r["check"]["median"] for r in M.values()))),
              TimeElevenMs=f"{max(r['check']['median'] for r in M.values()) / 1000:.1f}",
              GenDom=min(d for d in (3, 5, 7, 9, 11) if all(M[p, x]["generate"]["median"] > M[p, x]["check"]["median"]
                                                            for p in ("0.0001", "0.001") for x in (3, 5, 7, 9, 11) if x >= d)))
assert over == [("0.0001", d) for d in (5, 7, 9, 11)] + [("0.001", d) for d in (7, 9)]
rows = []
for d in (3, 5, 7, 9, 11):
    r = M["0.001", d]
    K, B, t = r["check"], r["check_tree_only"], r["bytes_few_vs_many_fired"]
    rows.append([d, *(num(round(x)) for x in (K["median"], K["p99"], r["check_without_parsing"]["median"], B["median"], B["p99"],
                 r["cert_bytes_mean"], r["cert_bytes_mean_tree_only"], *t["syndrome"], *t["opposite"]))])
table("abl", rows)
f = [M["0.001", d]["check_tree_only"]["median"] / M["0.001", d]["check"]["median"] for d in (3, 5, 7, 9, 11)]
macro |= dict(AblLo=f"{min(f):.1f}", AblHi=f"{max(f):.1f}")

# Distance and cross-checks
D = load("distance.json")
assert all(r["lower_bound"] == r["explicit_logical_fault"] == r["d"] for r in D) and D[-1]["d"] == 13
macro |= dict(DistMechs=num(D[-1]["mechanisms"]), DistBytes=num(D[-1]["cert_bytes"]), DistMs=f"{D[-1]['check_us'] / 1000:.1f}")
I = [load(f"ilp_d{d}.json") for d in (3, 5, 7)]
assert not any(r["differences"] for r in I)
h, s, z = load("hyper.json"), load("spec_check.json"), [load(f"fuzz_{i}.json") for i in (1, 2, 3)]
assert h["false_verdicts"] == 0 and s["models_with_a_difference"] == 0 and not any(r["false_verdicts"] for r in z)
out = lambda k: sum(c for r in z for a, c in r["outcome"].items() if a.endswith(k) and not a.startswith("verdicts"))
assert h["bounds_equal_minima"] == h["both_classes_possible"]
macro |= dict(IlpShots=num(sum(r["shots"] for r in I)), HyperModels=num(h["models"]), HyperExact=num(h["bounds_equal_minima"]), SpecModels=num(s["models"]), SpecFaults=num(s["faults"]),
              FuzzRuns=num(sum(r["runs"] for r in z) - out("unchanged")), FuzzRefused=num(out("file refused")), FuzzRejected=num(out("shot rejected")),
              KernelShots=sum(load(f"kernel_{i}.json")["shots"] for i in (1, 2, 3, 4)))
y = [load(f"fuzz_ranges_{i}.json") for i in (1, 2, 3)]
assert not any(r["false_verdicts"] for r in y)
macro |= dict(FuzzTwo=num(sum(r["runs"] - r["outcome"]["box: unchanged"] - r["outcome"]["path: unchanged"] for r in y)))
# Google 2024: every decoder against one certificate per shot
G = load("google2024.json")
assert all(r["bound_exact"] == r["shots"] for r in G)
PM, CO, CP, HA, LI = ("pymatching 2.4.0", "pymatching 2.4.0 correlated", "published correlated_matching", "published harmony", "published libra")
assert all(r["decoders"][PM]["wrong"] == 0 for r in G)
where = lambda r: (int(r["experiment"][1]), int(r["experiment"].split("/r")[1]))
rl = [r for r in G if r["prior"] == "rl_optimized"]
lengths = sorted({where(r)[1] for r in rl})
assert len(G) == 2 * 15 * (9 + 4 + 2) and len(lengths) == 15 and lengths[0] == 1 and lengths[-1] == 250
pct = lambda a, b: f"{100 * a / b:.2f}"


def shares(rs, field):
    """Percent over the experiments of a row; a dash if the decoder has no published predictions there."""
    has = [[r for r in rs if k in r["decoders"]] for k in (PM, CO, CP, HA, LI)]
    assert all(len(h) in (0, len(rs)) for h in has)
    return [pct(sum(r["decoders"][k][field] for r in h), sum(r["shots"] for r in h)) if h else "--" for k, h in zip((PM, CO, CP, HA, LI), has)]


rows = []
for d in (3, 5, 7):
    for t in (1, 10, 30, 50, 90, 170, 250):
        rs = [r for r in rl if where(r) == (d, t)]
        rows.append([(r"\midrule " if d > 3 and t == 1 else "") + str(d), t, num(sum(r["shots"] for r in rs)), *shares(rs, "wrong"), *shares(rs, "logical_errors")])
table("hw24", rows)
long = [r for r in rl if where(r) == (7, 250)]
part = [100 * sum(r["decoders"][k]["wrong"] for r in long) / sum(r["shots"] for r in long) for k in (CO, CP, HA, LI)]
for d in (3, 5, 7):         # "yet they make fewer logical errors"
    for t in lengths[1:]:
        rs = [r for r in rl if where(r) == (d, t)]
        e = [sum(r["decoders"][k]["logical_errors"] for r in rs) for k in (PM, CO, CP, HA, LI) if k in rs[0]["decoders"]]
        assert all(x < e[0] for x in e[1:]), (d, t, e)
macro |= dict(GtRoundsN=len(lengths), GtExps=len({r["experiment"] for r in G}), GtPairs=len(G), GtShots=num(sum(r["shots"] for r in G)), GtShotsM=f"{sum(r['shots'] for r in G) / 1e6:.1f}",
              GtDets=num(max(r["detectors"] for r in G)), GtOpen=num(sum(r["decoders"][PM]["open"] for r in G)), GtLongR=250,
              GtLongLo=f"{min(part):.0f}", GtLongHi=f"{max(part):.0f}")
rows = []
P24 = [next(r for r in rl if r["experiment"] == f"d7_at_q6_7/X/r{t}") for t in (10, 30, 50)]
for i in range(6):
    row = []
    for r in P24:
        x = r["postselection"][i]
        row += [f"{100 * x['accepted'] / r['shots']:.1f}", f"{100 * x['errors'] / x['accepted']:.2f}", f"[{100 * x['low']:.2f}, {100 * x['high']:.2f}]"]
    rows.append([x["threshold"] or "$>0$", *row])
table("post24", rows)
x = load("cross_check.json")
assert x["experiments_with_a_difference"] == 0
macro |= dict(CrossExps=x["experiments"], CrossShots=num(x["shots"]))
S = load("scan2024.json")
assert all(r["wrong"] == 0 and r["tight"] == r["certificates"] for r in S)
macro |= dict(ScanShots=num(sum(r["scanned"] for r in S)), ScanDiff=num(sum(r["differ"] for r in S)), ScanMargin=r"%.0f\cdot10^{%d}" % tuple(float(x) if i == 0 else int(x) for i, x in enumerate(f"{max(r['largest_margin'] or 0 for r in S):.0e}".split("e"))))
assert all(r["looked_at_again"] == r["differ"] for r in S)

# Nighthawk
N = load("nighthawk.json")
assert all(r["tight"] == r["shots"] for r in N)
rows, kinds = [], {"fig2": "memory, four strategies (Fig.~2)", "fig3": "stability (Fig.~3)", "fig7": "memory, data qubit left out (Fig.~7)", "fig8": "memory, $d=3$ patch (Fig.~8)",
                   "fig10": "stability, second code (Fig.~10)"}
for k, label in kinds.items():
    rs = [r for r in N if r["experiment"].split("/")[0] == k]
    s = lambda f: sum(r[f] for r in rs)
    rows.append([label, len(rs), num(s("shots")), num(s("wrong_real")), 0, num(s("radius")), num(s("open"))])
table("nh", rows)
bad = [r for r in N if r["wrong"]]
assert len(bad) == 2 and all(r["wrong"] == r["wrong_real"] and r["parallel_edges"] and r["tools_disagree"] == {"pymatching wrong, fusion-blossom correct": r["wrong"]} for r in bad)
assert not any("fusion-blossom wrong" in k for r in N for k in r["tools_disagree"])
macro |= dict(NhExps=len(N), NhShots=num(sum(r["shots"] for r in N)), NhWrong=num(sum(r["wrong"] for r in N)), NhTieExps=sum(r["radius"] == r["shots"] for r in N))

# Robust verdicts
B = {(b, t): load(f"robust/google_d7_{b}_r{t:02d}.json") for t in (1, 10, 13, 30, 50, 90) for b in "XZ" if (R / f"robust/google_d7_{b}_r{t:02d}.json").exists()}
rows, eps = [], []
for (b, t), r in sorted(B.items(), key=lambda x: (x[0][0], x[0][1])):
    n, x = r["shots"], r["box"]
    assert r["decision_differs"] == r["differs_and_not_robust"] and x["wrong"] == 0 and sum(x.values()) == n
    p1 = lambda v: f"{100 * v / n:.1f}"
    of = lambda x: f"{100 * x['correct'] / x['shots']:.1f}"
    rows.append([(r"\midrule " if (b, t) == ("Z", 1) else "") + f"${b}$", t, num(n), p1(x["correct"]), p1(x["wrong"]), p1(x["refutable"]), p1(x["undecided"]), of(r["box_without_factor"]), p1(r["simple_bound"]), p1(r["decision_differs"])])
    if b == "X":
        eps.append([t, *(of(r["relative"][e]) for e in ("0.01", "0.02", "0.05", "0.1", "0.2"))])
table("robust", rows)
table("releps", eps)
r = B["X", 13]
macro |= dict(RbWidth=f"{r['interval_width_quantiles']['0.5']:.2f}", RbWeight=f"{r['median_weight']:.1f}", RbFactor=f"{r['factor']:.2f}",
              RbThin=num(sum(x["refutable_only_after_rounding"] for x in B.values())), RbShots=num(sum(x["shots"] for x in B.values())),
              RbBox=f"{100 * r['box']['correct'] / r['shots']:.0f}", RbNoFactor=f"{100 * r['box_without_factor']['correct'] / r['box_without_factor']['shots']:.0f}", RbSimple=f"{100 * r['simple_bound'] / r['shots']:.0f}",
              RbErr=num(r["logical_errors"]), RbErrRobust=num(r["logical_errors_robust"]), RbErrGap=num(r["logical_errors_same_number_by_gap"]),
              RbRest=f"{100 - 100 * r['box']['correct'] / r['shots']:.0f}", RbErrRest=f"{100 - 100 * r['logical_errors_robust'] / r['logical_errors']:.0f}", RbNotGap=f"{r['largest_gap_not_robust']:.1f}", RbGap=f"{r['smallest_gap_robust']:.2f}")

macro |= dict(zip(("RbLongLo", "RbLongHi"), sorted((f"{100 * B[b, 90]['box']['correct'] / B[b, 90]['shots']:.0f}" for b in "XZ"), key=int)))

# Radius of a decision
D = {(b, t): load(f"radius/google_d7_{b}_r{t:02d}.json") for t in (1, 13, 30) for b in "XZ"}
r = D["X", 13]
rows = []
for i, l in enumerate(r["levels"]):
    x = [f"{100 * v['levels'][i][k] / v['shots']:.1f}" for t in (1, 13, 30) for b in "XZ" for v in [D[b, t]] for k in ("proven", "refuted")]
    rows.append([f"{100 * l['level']:.1f}\\,\\%", *x, num(l["errors"]), num(l["errors_same_number_by_gap"])])
table("radius", rows)
assert all(0.98 < l["errors"] / l["errors_same_number_by_gap"] < 1.03 for l in r["levels"] if l["level"] < 0.03)
at = next(l for l in r["levels"] if l["level"] == 0.08)
assert all(l["errors"] >= l["errors_same_number_by_gap"] for l in r["levels"] if l["level"] >= 0.02)
macro |= dict(RaHeld=f"{100 * r['held_quantiles']['0.5']:.0f}", RaBroken=f"{100 * r['broken_quantiles']['0.5']:.0f}", RaErr=num(at["errors"]), RaErrGap=num(at["errors_same_number_by_gap"]), RaErrAt="8")

# Decisions along the path between two models
SHOWN = (1, 10, 13, 30, 50, 90, 170, 250)
W = {(b, t): load(f"path/google_d7_{b}_r{t:02d}.json") for t in (1, 10, 13, 30, 50, 70, 90, 110, 130, 150, 170, 190, 210, 230, 250) for b in "XZ"}
rows = []
for (b, t), r in sorted(W.items()):
    n = r["shots"]
    p = lambda v: f"{100 * v / n:.2f}"
    assert r["constant"] + r["refutable"] + r["undecided"] == n
    if t in SHOWN:
        rows.append([(r"\midrule " if (b, t) == ("Z", 1) else "") + f"${b}$", t, num(n), p(r["constant"]), p(r["constant"] - r["faults_per_proof"]["1"]), p(r["refutable"]), p(r["undecided"]),
                     num(r["decision_differs_at_the_ends"]), num(r["refutable_only_inside"]), f"{r['bytes_per_shot'] / 1000:.1f}", *(f"{1000 * s / n:.2f}" for s in r["seconds_generate_check"])])
table("path", rows)
total = lambda k: sum(r[k] for r in W.values())
macro |= dict(PaShots=num(total("shots")), PaOpen=num(total("undecided")), PaInside=num(total("refutable_only_inside")), PaRounds=max(t for _, t in W), PaLengths=len({t for _, t in W}), PaShown=len(SHOWN), PaBytes=f"{max(r['bytes_per_shot'] for r in W.values()) / 1000:.0f}",
              PaLong=f"{100 * min(W[b, 250]['constant'] / W[b, 250]['shots'] for b in 'XZ'):.0f}")

# IBM repetition code
J = load("ibm.json")
K = [(j, c) for j in J for c in j["chains"] if "skipped" not in c]
assert all(c["tight"] == c["syndromes"] and c["pymatching"]["wrong"] == 0 and c["tools_differ"] == 0 for _, c in K)
rate = lambda j: sum(c.get("logical_errors", 0) for c in j["chains"]) / max(sum(c.get("shots", 0) for c in j["chains"]), 1)
odd = [j["job"] for j in J if rate(j) > 0.5]          # the circuit flips all data qubits once more than the recorded bits show
assert odd == ["ibm_kingston/d9_r9/job_5", "ibm_pittsburgh/d9_r9/job_5"] and all(rate(j) > 0.99 for j in J if j["job"] in odd)
rows = []
for d in (3, 5, 7, 9, 11):
    err = lambda f: sum(c["all"][f] for j, c in K if j["d"] == d and "all" in c and j["job"] not in odd)
    cs = [c for j, c in K if j["d"] == d]
    a = [c["all"] for c in cs if "all" in c]
    s = lambda f: sum(x[f] for x in a)
    assert s("wrong") == 0
    p2 = lambda v: f"{100 * v / s('shots'):.2f}"
    rows.append([d, sum(j["d"] == d for j in J), num(sum(c["shots"] for c in cs)), 0, num(s("shots")), p2(s("correct")), p2(s("refutable")), p2(s("undecided")), p2(s("decision_differs")),
                 num(err("logical_errors")), num(err("logical_errors_robust"))])
table("ibm", rows)
macro |= dict(IbmRobLo=min(r[5] for r in rows), IbmRobHi=max(r[5] for r in rows))
ratio = sorted(c["fired_fraction"] / c["fired_fraction_model"] for _, c in K)
macro |= dict(IbmJobs=len(J), IbmShots=num(sum(c["shots"] for _, c in K)), IbmShotsM=f"{sum(c['shots'] for _, c in K) / 1e6:.1f}", IbmChains=num(len(K)), IbmDays=f"{max(c['all']['days'] for _, c in K if 'all' in c):.0f}", IbmSnaps=max(c["all"]["models"] for _, c in K if "all" in c), IbmSkipped=num(sum("skipped" in c for j in J for c in j["chains"])),
              IbmFireLo=f"{ratio[len(ratio) // 20]:.1f}", IbmFireHi=f"{ratio[-len(ratio) // 20]:.1f}")

# Colour code
Q = load("colour.json")
rows = []
for k in sorted({(r["d"], r["rounds"], r["prior"]) for r in Q}):
    rs = [r for r in Q if (r["d"], r["rounds"], r["prior"]) == k]
    s = lambda f: num(sum(map(f, rs)))
    rows.append([k[0], k[1], {"frequency_calibrated": "calibrated", "si1000": "SI1000"}[k[2]], len(rs), s(lambda r: r["shots"]), s(lambda r: r["proven"]), s(lambda r: r["gap_exact"]),
                 *(s(lambda r: r["decoders"][x]["wrong"]) for x in ("simplex", "chromobius", "neural"))])
table("colour", rows)
opened = [x for r in Q for x in r["open_shots"]]
macro |= dict(ColOpen=len(opened), ColOpenMax=f"{max(x[2] for x in opened):.2f}")
macro |= dict(ColBig=max(r["largest_mechanism"] for r in Q), ColShots=num(sum(r["shots"] for r in Q)), ColProven=num(sum(r["proven"] for r in Q)), ColSimplex=num(sum(r["decoders"]["simplex"]["wrong"] for r in Q)))

x = [g for r in Q for g in r["decoders"]["simplex"].get("gap_at_least_in_wrong", [])]
assert len(x) == sum(r["decoders"]["simplex"]["wrong"] for r in Q)
again = load("colour_recheck.json")
assert all(e["same_detectors_twice"] == 0 and all(s["agrees_with_text"] for s in e["shots"]) for e in again)
assert sum(len(e["shots"]) for e in again) == sum(r["decoders"]["simplex"]["wrong"] for r in Q if r["d"] == 3)
macro |= dict(ColRecheck=sum(len(e["shots"]) for e in again), ColPriors=sum(len(e["shots"]) for e in again if e["experiment"] == "d3_east/X/r07"))
macro |= dict(ColSimplexBig=sum(g > 0.5 for g in x), ColSimplexMax=f"{max(x):.1f}")

# Several observables
rows = []
for f in ("toric3_r1_p0.05", "toric5_r1_p0.05", "toric7_r1_p0.05", "toric5_r5_p0.01", "toric7_r7_p0.01", "bb72_r1_p0.03", "bb72_r1_p0.05", "bb72_r3_p0.01", "bb72_r6_p0.005", "bb72_r6_p0.01"):
    r = load(f"multi/{f}.json")
    n, t = r["shots"], r["radius_with_bound_equal_to_weight"]
    assert r["correct"] + r["radius"] == n
    rows.append([(r"\midrule " if f == "bb72_r1_p0.03" else "") + (r"$[[72,12,6]]$" if r["code"] == "bb72" else f"toric, $L={r['code'][5:]}$"), r["observables"], r["rounds"], r["p"], num(n), num(r["correct"]), num(t), num(r["radius"] - t),
                 f"{1000 * r['cpu_seconds_per_shot']:.0f}", f"{r['check_ms_per_shot']:.2f}"])
table("multi", rows)

# PyMatching's own duals
rows, gain = [], []
for p in ("0.001", "0.003"):
    for d in (3, 5, 7, 9, 11):
        r = load(f"duals/d{d}_p{p}.json")
        a, c, n = r["pymatching"], r["certify"], r["shots"]
        assert a["bound_exact"] == c["bound_exact"] == n
        gain.append((c["generate_us_mean"] / a["generate_us_mean"], (a["generate_us_mean"] + a["check_us_mean"]) / a["decode_only_us_mean"], d))
        us = lambda x: num(round(x)) if x >= 20 else f"{x:.1f}"
        rows.append([sci[float(p)], d, num(n), us(a["decode_only_us_mean"]), us(a["generate_us_mean"] - a["decode_only_us_mean"]), us(a["check_us_mean"]), us(c["generate_us_mean"]), us(c["check_us_mean"]), f"{gain[-1][1]:.1f}"])
rows[5][0] = r"\midrule " + rows[5][0]
table("duals", rows)
macro |= dict(DualGainLo=f"{min(g[0] for g in gain):.0f}", DualGainHi=f"{max(g[0] for g in gain):.0f}", DualTotalLo=f"{min(g[1] for g in gain):.0f}", DualTotalHi=f"{max(g[1] for g in gain):.0f}")
(OUT / "numbers.tex").write_text("".join(f"\\newcommand{{\\{k}}}{{{v}}}\n" for k, v in macro.items()), encoding="utf-8", newline="\n")
