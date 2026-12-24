"""Write the tables and numbers of the second paper from results/regions (run: python paper2/tables.py [OUT_DIR])."""
import ast
import json
import math
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
OUT = Path(sys.argv[1]) if len(sys.argv) > 1 else HERE
R = HERE.parent / "results/regions"
num = lambda x: f"{x:,}".replace(",", r"\,")
macro = {}


def table(name, rows):
    (OUT / f"tab_{name}.tex").write_text("".join(" & ".join(map(str, r)) + r" \\" + "\n" for r in rows), encoding="utf-8", newline="\n")


def small(x):
    """A number for a table: two significant digits below 10, whole numbers above."""
    return f"{x:.2g}" if x < 1 else f"{x:.1f}" if x < 10 else num(round(x))


ROUNDS = (10, 13, 30, 50, 90)
box = {(n, b): json.loads((R / f"box/{b}_r{n}_n5000.json").read_text(encoding="utf-8")) for n in ROUNDS for b in "XZ"}
sets = {(n, b, g): json.loads((R / f"sets/{b}_r{n}_{g}.json").read_text(encoding="utf-8")) for n in ROUNDS for b in "XZ" for g in ("all", "kind", "quarter")}

# The same runs without looking ahead before a branch
first = {k: json.loads((R / f"box_look1/{k[1]}_r{k[0]}_n5000.json").read_text(encoding="utf-8")) for k in box}
assert all(first[k]["single"] == box[k]["single"] and box[k]["look"] == 8 and first[k]["leaves"]["median"] >= box[k]["leaves"]["median"] for k in box)

rows = []
for (n, b), r in box.items():
    one, tree = r["single"], r["branch"]
    assert "wrong" not in one | tree and sum(tree.values()) == r["shots"]
    both = lambda k, f: f"{f(r[k]['median'])} / {f(r[k]['max'])}"
    rows.append([n, f"${b}$", num(r["shots"]), *(num(x.get(k, 0)) for x in (one, tree) for k in ("correct", "refutable", "undecided")),
                 both("leaves", lambda x: num(round(x))), both("kilobytes", small), both("generate_ms", small), both("check_ms", small)])
table("box", rows)
total = lambda k, kind, rs=ROUNDS: sum(r[k].get(kind, 0) for (n, _), r in box.items() if n in rs)
seconds = lambda runs: sum(r["seconds_branch"][0] for r in runs.values())
long_ = [(first[90, b]["leaves"]["median"], box[90, b]["leaves"]["median"]) for b in "XZ"]
macro |= dict(BxFirstLeft=num(sum(r["branch"].get("undecided", 0) for r in first.values())), BxFirstLong=num(sum(first[90, b]["branch"].get("undecided", 0) for b in "XZ")),
              BxTimes=f"{seconds(box) / seconds(first):.1f}", BxMedX=num(round(long_[0][1])), BxMedZ=num(round(long_[1][1])),
              BxMedFirstX=num(round(long_[0][0])), BxMedFirstZ=num(round(long_[1][0])))
macro |= dict(BxOpen=num(total("single", "undecided")), BxNowHold=num(total("settled", "correct")), BxNowFail=num(total("settled", "refutable")),
              BxLeft=num(total("branch", "undecided")), BxOpenShort=num(total("single", "undecided", (10, 13))),
              BxOpenLong=num(total("single", "undecided", (90,))), BxLeftLong=num(total("branch", "undecided", (90,))),
              BxFail=num(total("branch", "refutable")), BxFailReal=num(sum(r["refuted_unrounded"] for r in box.values())),
              BxOpenMax=small(max(r["generate_ms_open"]["max"] for r in box.values() if r["generate_ms_open"]) / 1000),
              BxMaxMB=f"{max(r['kilobytes']['max'] for r in box.values()) / 1000:.0f}",
              BxLongHi=f"{max(100 * box[90, b]['branch']['correct'] / box[90, b]['shots'] for b in 'XZ'):.0f}",
              BxLongMax=f"{max(100 * (box[90, b]['branch']['correct'] + box[90, b]['branch'].get('undecided', 0)) / box[90, b]['shots'] for b in 'XZ'):.0f}")

assert not total("branch", "undecided", (10, 13))      # the abstract says so

rows = []
for n in ROUNDS:
    for b in "XZ":
        s = [sets[n, b, g] for g in ("all", "kind", "quarter")]
        v = [x["by_shot"] for x in s]
        assert len({len(x) for x in v}) == 1 and all(set(x) <= set("hfu") for x in v)
        # the sets are nested: a decision that fails on the path fails on the larger sets, and one that holds there holds on the path
        for x in v[1:]:
            assert not any(a + c in ("fh", ) for a, c in zip(v[0], x)), (n, b)
        share = lambda ok, open_, of: f"{100 * ok / of:.1f}" + (f" ({open_})" if open_ else "")
        q = box[n, b]
        rows.append([n, f"${b}$", num(len(v[0])), *(share(x.count("h"), x.count("u"), len(x)) for x in v),
                     share(q["branch"]["correct"], q["branch"].get("undecided", 0), q["shots"])])
table("span", rows)

every = "".join(s["by_shot"] for s in sets.values())
kind = [sets[90, b, "kind"]["by_shot"] for b in "XZ"]
macro |= dict(SpTotal=num(len(every)), SpDecided=num(len(every) - every.count("u")), SpHold=num(every.count("h")), SpFail=num(every.count("f")),
              SpHoldReal=num(sum(s["unrounded"]["holds"] for s in sets.values())), SpFailReal=num(sum(s["unrounded"]["fails"] for s in sets.values())),
              SpMix=num(sum(s["one_mix"] for s in sets.values())), SpTree=num(sum(s["trees"] for s in sets.values())),
              SpMixMax=max(s["largest_mix"] for s in sets.values()),
              SpOneShare=f"{100 * sum(s['one_witness'] for s in sets.values()) / every.count('h'):.0f}",
              SpKindLong="--".join(sorted({f"{100 * k.count('h') / len(k):.0f}" for k in kind}, key=float)))
NAME = {"all": "path", "kind": "by kind", "quarter": "by quarter"}
rows = []
for n in (13, 50, 90):
    for g in NAME:
        s = sets[n, "Z", g]
        rows.append([n, NAME[g], num(s["one_witness"]), num(s["one_mix"]), num(s["trees"]), num(s["most_leaves"]),
                     *(f"{small(s[k]['median'])} / {small(s[k]['max'])}" for k in ("kilobytes", "generate_ms", "check_ms"))])
table("cost", rows)
rows = []
hyper = [json.loads((R / f"hyper/{d}_{b}_r{n}_{e}.json").read_text(encoding="utf-8")) for d, n in (("d3_east", "03"), ("d3_east", "07"), ("d5", "03")) for b in "XZ" for e in (0.1, 0.2)]
for r in hyper:
    _, d, b, n = r["experiment"].split("/")
    v = r["verdicts"]
    assert set(v) <= {"holds", "refuted", "fails", "open"} and r["one_leaf"] + r["trees"] == v.get("holds", 0)
    rows.append([d[1], int(n[1:]), f"${b}$", num(r["mechanisms"]), f"{100 * r['eps']:.0f}", r["shots"], r["one_leaf"], r["trees"],
                 v.get("refuted", 0), *(f"{small(r[k]['median'] / c)} / {small(r[k]['max'] / c)}" for k, c in (("kilobytes", 1), ("generate_ms", 1000), ("check_ms", 1)))])
table("hyper", rows)
assert all(r["refuted_unrounded"] == r["verdicts"].get("refuted", 0) for r in hyper)      # the text says so
factor = {b: {f"{sets[n, b, g]['factor']:.4f}" for n in ROUNDS for g in ("all", "kind", "quarter")} for b in "XZ"}
assert all(len(x) == 1 for x in factor.values())
macro |= dict(ScaleX=min(factor["X"]), ScaleZ=min(factor["Z"]))
assert all(set(r["verdicts"]) <= {"holds", "refuted"} for r in hyper)
count = lambda *k: sum(r["verdicts"].get(x, 0) for r in hyper for x in k)
macro |= dict(HySets=len(hyper), HyShots=num(sum(r["shots"] for r in hyper)), HyHold=num(count("holds")), HyFail=num(count("refuted")),
              HyGenMed=math.ceil(max(r["generate_ms"]["median"] for r in hyper) / 1000),
              HyGenMax=num(round(max(r["generate_ms"]["max"] for r in hyper) / 1000)),
              HyTree=num(sum(r["trees"] for r in hyper)), HyLeaves=round(max(r["leaves"]["max"] for r in hyper if r["leaves"])))
# Checks of the theory on small cases (scripts/verify.py repeats them and compares)
T = json.loads((R / "theory.json").read_text(encoding="utf-8"))
ints = lambda line: [int(x) for x in re.findall(r"\d+", line)]
exhaustive = lambda kind: sum(sum(ints(T[k][0])[2:]) for k in T if k.startswith(f"audit {kind}"))
assert all("no disagreement" in T[k][0] for k in T if k.startswith("audit"))
at_boundary = [ast.literal_eval(x.split("= ")[1]) for x in T["critical arc at the boundary"]]
boxes = ast.literal_eval(T["generator on boxes"][0])
on_sets = ast.literal_eval(T["generator on sets"][0].split("}")[0] + "}")
assert all(a == b or (a, b) == ("tie", "undecided") for a, b in on_sets)
false = {k: n for k, n in boxes.items() if k[0] in ("refutable", "wrong")}
assert all(k[1] in ("refutable", "wrong") for k in false)
true = {k: n for k, n in boxes.items() if k[0] == "correct"}
assert all(k[1] == "correct" for k in true)
chain = {x.split()[0] + x.split()[1]: ints(x) for x in T["tree chain"]}
short = {ints(x)[0]: ints(x)[2] for x in T["rerouting chain"]}
bend = {v[0]: v[1] for k, v in chain.items() if k.startswith("changes")}
trees = {v[0]: v for k, v in chain.items() if not k.startswith("changes")}
assert all(v[2] == 2 ** k for k, v in trees.items()) and len(trees) == 10
macro |= dict(ThArc=num(ints(T["critical arc"][0])[0]), ThEdge=num(sum(at_boundary[0])), ThOne=num(sum(at_boundary[1]) + ints(T["one detector"][0])[0]),
              ThAllOne=num(exhaustive("one")), ThAllArc=num(exhaustive("arc")), ThTreeBytes=num(trees[10][3]), ThRerouteBytes=num(short[10]),
              ThBendA=num(bend[4]), ThBendB=num(bend[10]), ThBendC=num(bend[16]),
              ThBoxFail=num(sum(false.values())), ThBoxTrue=num(sum(true.values())), ThBoxTrees=num(sum(n for k, n in true.items() if k[2])),
              ThSetHold=num(on_sets["holds", "holds"]), ThSetFail=num(on_sets["fails", "fails"]), ThSetTie=num(on_sets["tie", "undecided"]),
              ThSetAll=num(on_sets["holds", "holds"] + on_sets["fails", "fails"]))
(OUT / "numbers.tex").write_text("".join(f"\\newcommand{{\\{k}}}{{{v}}}\n" for k, v in macro.items()), encoding="utf-8", newline="\n")
print(macro)
