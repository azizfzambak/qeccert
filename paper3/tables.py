"""Write the tables, figure data and numbers of the third paper (run: python paper3/tables.py [OUT_DIR]; needs qecref, NumPy, Stim).

From reference/dataset (certificates, predictions, true flips) and results/reference (decoder runs, tighter enclosures, older raw results).
"""
import math
import re
import sys
from fractions import Fraction
from pathlib import Path

import numpy as np
import stim

from qecref import Certificates, compare

HERE = Path(__file__).resolve().parent
OUT = Path(sys.argv[1]) if len(sys.argv) > 1 else HERE
DATA, RES = HERE.parent / "reference/dataset", HERE.parent / "results/reference"
num = lambda x: f"{x:,}".replace(",", "{,}")
macro = {}


def write(name, text):
    (OUT / name).write_text(text, encoding="utf-8", newline="\n")


def table(name, rows):
    write(f"tab_{name}.tex", "".join(" & ".join(map(str, r)) + r" \\" + "\n" for r in rows))


def bits(f):
    return stim.read_shot_data_file(path=str(f), format="b8", num_observables=1)[:, 0].astype(np.int8)


def join(parts):
    return Certificates(*(np.concatenate([getattr(p, n) for p in parts]) for n in Certificates.COLUMNS))


def tail(q, k):
    """Upper limit on P(at least k failures) for independent failures with probabilities q: 1 minus a lower limit on P(fewer than k).

    Integers in units of 2^-ONE. Each q is rounded up, which can only raise the result; every product is rounded down."""
    ONE = 100
    law = np.zeros(int(k), object)
    law[0] = 1 << ONE
    for x in q:
        u = int(math.ceil(Fraction(float(x)) * (1 << ONE)))
        up = law * u
        law = law * ((1 << ONE) - u)
        law[1:] += up[:-1]
        law >>= ONE
    return math.nextafter(float(Fraction((1 << ONE) - int(law.sum()), 1 << ONE)), 1)


def sci(p):                                   # rounded up
    if p >= 0.01:
        return f"{math.ceil(p * 1000) / 1000:.3f}"
    b = math.floor(math.log10(p))
    a = math.ceil(p / 10 ** b * 10 - 1e-9) / 10
    a, b = (a, b) if a < 10 else (1.0, b + 1)
    return rf"{a}\times10^{{{int(b)}}}"


sets = {d: sorted(DATA.glob(f"d{d}_*")) for d in (5, 7)}
certs = {d: [Certificates.load(e / "certificates.csv") for e in sets[d]] for d in sets}
cert = {d: join(certs[d]) for d in sets}
actual = {d: np.concatenate([bits(e / "obs_flips_actual.b8") for e in sets[d]]) for d in sets}

# ---- coverage and time
rows = []
for d in sets:
    groups = {}
    for e, c in zip(sets[d], certs[d]):
        groups.setdefault(e.name.split("_at_")[1][:4].rstrip("_"), []).append(c)
    for patch, cs in groups.items():
        c = join(cs)
        rows.append([d, rf"\texttt{{{patch.replace('_', ',')}}}", num(len(c)), num(c.certified.sum()), f"{100 * c.certified.mean():.2f}",
                     f"{np.median(c.seconds):.2f}", f"{c.seconds.mean():.1f}", f"{c.seconds.max():.0f}"])
table("coverage", rows)
for d, w in ((5, "Five"), (7, "Seven")):
    c = cert[d]
    macro |= {f"Shots{w}": num(len(c)), f"Cert{w}": num(c.certified.sum()), f"Open{w}": num((~c.certified).sum()), f"CertPct{w}": f"{100 * c.certified.mean():.{2 if d == 5 else 1}f}",
              f"Med{w}": f"{np.median(c.seconds):.2f}", f"Mean{w}": f"{c.seconds.mean():.1f}", f"Max{w}": f"{c.seconds.max():.0f}",
              f"Second{w}": f"{100 * (c.certified & (c.seconds <= 1)).mean():.0f}"}
    t = np.sort(np.where(c.certified, c.seconds, np.inf))
    at = np.geomspace(.02, 600, 120)
    write(f"fig_time_d{d}.dat", "s share\n" + "".join(f"{x:.4g} {100 * (t <= x).mean():.3f}\n" for x in at))

# ---- decoders on the certified shots
pred = {}
for d in sets:
    p = {f.stem[10:]: np.concatenate([bits(e / f.name) for e in sets[d]]) for f in sets[d][0].glob("predicted_*.b8")}
    for r in (RES / "decoders_on_certified_shots/runs").iterdir():
        p[r.name] = np.concatenate([np.load(r / f"{e.name}.npz")["pred"] for e in sets[d]]).astype(np.int8)
    pred[d] = p
NAMES = [("guided_whole", r"Guided Frontier, whole~\cite{leverrier2026guided}", "Guided"), ("frontier", r"Frontier~\cite{leverrier2026}", "Frontier"),
         ("qecref_accurate", r"\texttt{qecref decode}, accurate", "Accurate"), ("qecref_main", r"\texttt{qecref decode}, main", "Main"),
         ("tesseract_short", r"Tesseract, short beam~\cite{beni2025}", "Tesseract"), ("tesseract_long", "Tesseract, long beam", "TesseractLong"),
         ("google_libra", r"Libra~\cite{jones2024}", "Libra"), ("google_harmony", r"Harmony~\cite{shutty2024}", "Harmony"),
         ("guided_css", "Guided Frontier, split", "Css"), ("google_correlated_matching", "Correlated matching", "Corr"),
         ("pymatching", r"Matching~\cite{higgott2025sparse}", "Matching")]
rows = []
one = lambda x: f"{x:.1f}" if x >= .05 else r"$<$0.1"
for key, name, tag in NAMES:
    row = [name]
    for d, w in ((5, "Five"), (7, "Seven")):
        r = compare(cert[d], pred[d][key], actual[d])
        ok = cert[d].certified
        differs = int((pred[d][key] != cert[d].decision)[~ok].sum())
        row += [r.not_optimal, one(r.expected_excess[0]), f"[{r.expected_excess[1]:.1f}, {math.ceil(r.expected_excess[2] * 10) / 10:.1f}]", r.failures] if d == 5 else [r.not_optimal, differs, r.failures]
        macro |= {f"Not{tag}{w}": r.not_optimal, f"Fail{tag}{w}": r.failures, f"Avoid{tag}{w}": one(r.expected_excess[0]), f"AvoidHigh{tag}{w}": f"{math.ceil(r.expected_excess[2] * 10) / 10:.1f}"}
    rows.append(row)
own = {d: int((cert[d].decision != actual[d]).sum()) for d in sets}
rows.append([r"\emph{certified reference}", 0, 0, "", own[5], 0, 0, own[7]])
table("decoders", rows)
from scipy.stats import spearmanr
fails = {k: int((pred[7][k] != actual[7])[~cert[7].certified].sum()) for k, *_ in NAMES}
macro |= dict(OpenFailMin=min(fails.values()), OpenFailMax=max(fails.values()),
              RankCorr=f"{spearmanr([r[1] for r in rows[:-1]], [r[4] for r in rows[:-1]])[0]:.2f}")
bad = {k: (pred[5][k] != cert[5].decision) & cert[5].certified for k in pred[5]}
macro |= dict(BothTL=int((bad["tesseract_short"] & bad["google_libra"]).sum()), RefFailFive=own[5], RefFailSeven=own[7],
              TessLongChanged=int(sum((pred[d]["tesseract_short"] != pred[d]["tesseract_long"]).sum() for d in sets)),
              NotCorrPct=f"{100 * bad['google_correlated_matching'].mean():.1f}", NotLibraPct=f"{100 * bad['google_libra'].mean():.1f}",
              NotMatchPct=f"{100 * bad['pymatching'].mean():.1f}")
c = cert[7]
macro |= dict(OpenFailSeven=int((c.decision != actual[7])[~c.certified].sum()), CertFailSeven=int((c.decision != actual[7])[c.certified].sum()))
best = lambda k: sorted(100 * max(cert[5].p1_low[i], 1 - cert[5].p1_high[i]) for i in np.flatnonzero(bad[k]))
macro |= dict(GuidedMissLow=f"{best('guided_whole')[0]:.2f}", GuidedMissHigh=f"{best('guided_whole')[-1]:.2f}")

# ---- chip against model
ref = {d: compare(cert[d], cert[d].decision, actual[d]) for d in sets}
for d, w in ((5, "Five"), (7, "Seven")):
    e = ref[d].expected_best
    macro |= {f"Exp{w}": f"{e[0]:.1f}", f"ExpLow{w}": f"{e[1]:.1f}", f"ExpHigh{w}": f"{e[2]:.1f}", f"Sigma{w}": f"{ref[d].sigma:.1f}"}
D = cert[5].decision
wrong_high = lambda c, d: np.where(d == 1, 1 - c.p1_low, c.p1_high)
wrong_low = lambda c, d: np.where(d == 1, 1 - c.p1_high, c.p1_low)
high, low, kept, again, seconds = [], [], [], 0, 0.0
for e, old in zip(sets[5], certs[5]):
    a, b = (Certificates.load(RES / f"tight/{e.name}.{x}.csv") for x in ("first", "second"))
    assert len(a) == len(old) and (a.shot == old.shot).all()
    d = old.decision
    h, l = np.minimum(wrong_high(a, d), wrong_high(old, d)), np.maximum(wrong_low(a, d), wrong_low(old, d))
    k = np.where(d == 1, a.mass_0, a.mass_1) / (a.mass_0 + a.mass_1)
    h[b.shot], l[b.shot] = np.minimum(h[b.shot], wrong_high(b, d[b.shot])), np.maximum(l[b.shot], wrong_low(b, d[b.shot]))
    k[b.shot] = np.where(d[b.shot] == 1, b.mass_0, b.mass_1) / (b.mass_0 + b.mass_1)
    assert (l <= h).all()                     # enclosures of different runs never contradict each other
    high.append(h); low.append(l); kept.append(k); again += len(b); seconds += a.seconds.sum() + b.seconds.sum()
high, low, kept = map(np.concatenate, (high, low, kept))
fail = D != actual[5]
now = high < .5
assert fail.sum() == own[5]
macro |= dict(TightLow=f"{low.sum():.1f}", TightHigh=f"{high.sum():.1f}", TightKept=f"{kept.sum():.1f}", TightP=sci(tail(high, own[5])),
              TightAgain=num(again), TightHours=f"{seconds / 3600:.1f}", TightCert=num(int(now.sum())), TightOver=f"{100 * (own[5] / high.sum() - 1):.0f}",
              TightSurplus=f"{own[5] - high.sum():.0f}")
groups = np.array([e.name for e in sets[5]]).repeat(1000)
rows, above = [], 0
for e in sets[5]:
    m = groups == e.name
    above += fail[m].sum() > high[m].sum()
    patch, basis = re.match(r"d5_at_(q\d_\d)_([XZ])", e.name).groups()
    rows.append([rf"\texttt{{{patch.replace('_', ',')}}}", f"${basis}$", f"{low[m].sum():.1f}", f"{high[m].sum():.1f}", fail[m].sum(), f"{tail(high[m], fail[m].sum()):.3f}"])
rows.append([r"\textbf{all}", "", f"{low.sum():.1f}", f"{high.sum():.1f}", own[5], f"${sci(tail(high, own[5]))}$"])
table("chip", rows)
macro["TightAbove"] = above
for name, m in (("Sure", high <= .05), ("Doubt", high > .05)):
    macro |= {f"{name}Shots": num(int(m.sum())), f"{name}High": f"{high[m].sum():.1f}", f"{name}Fail": fail[m].sum(), f"{name}P": f"{tail(high[m], fail[m].sum()):.4f}"}
for k, t in (("google_libra", "Libra"), ("guided_whole", "Guided")):
    macro[f"Excess{t}"] = compare(cert[5], pred[5][k], actual[5]).failures - own[5]

# ---- the same test on shots that were never certified
def loose(old, first, second, d):
    """Smallest proven upper and largest proven lower limit on the failure probability over all runs of a shot."""
    h, l = wrong_high(old, d), wrong_low(old, d)
    h, l = np.minimum(h, wrong_high(first, d)), np.maximum(l, wrong_low(first, d))
    if second is not None:
        i = np.searchsorted(np.sort(first.shot), second.shot)
        i = np.argsort(first.shot)[i]
        h[i], l[i] = np.minimum(h[i], wrong_high(second, d[i])), np.maximum(l[i], wrong_low(second, d[i]))
    assert (l <= h).all()
    return l, h
F = RES / "fresh"
new = {d: {k: [] for k in ("low", "high", "fail", "cert", "name", "seconds")} for d in (5, 7)}
work = 0.0
for f in sorted(F.glob("d*.default.csv")):
    stem = f.name[:-len(".default.csv")]
    d = int(stem[1])
    c = Certificates.load(f)
    out = np.loadtxt(F / f"{stem}.outcome.txt", dtype=int)
    assert (out[:, 0] == c.shot).all()
    dec = c.decision.astype(int)
    l = h = np.zeros(len(c))
    if d == 5:
        a = Certificates.load(F / f"{stem}.first.csv")
        b = Certificates.load(F / f"{stem}.second.csv") if (F / f"{stem}.second.csv").exists() else None
        l, h = loose(c, a, b, dec)
        work += a.seconds.sum() + (b.seconds.sum() if b is not None else 0) + c.seconds.sum()
    for k, v in zip(new[d], (l, h, dec != out[:, 1], c.certified, np.repeat(stem.split(".")[0], len(c)), c.seconds)):
        new[d][k].append(v)
new = {d: {k: np.concatenate(v) for k, v in x.items()} for d, x in new.items()}
x, k = new[5], int(new[5]["fail"].sum())
macro |= dict(FreshShots=num(len(x["fail"])), FreshFail=k, FreshLow=f"{x['low'].sum():.1f}", FreshHigh=f"{math.ceil(x['high'].sum() * 10) / 10:.1f}", FreshP=sci(tail(x["high"], k)),
              FreshOver=f"{100 * (k / x['high'].sum() - 1):.0f}", FreshCert=num(int(x["cert"].sum())), FreshOpen=int((~x["cert"]).sum()), FreshHours=f"{work / 3600:.1f}",
              FreshSevenShots=len(new[7]["cert"]), FreshSevenCert=int(new[7]["cert"].sum()), FreshSevenPct=f"{100 * new[7]['cert'].mean():.1f}",
              FreshPct=f"{100 * k / len(x['fail']):.2f}", FreshHighPct=f"{100 * x['high'].mean():.2f}")
rows, above = [], 0
for n in np.unique(x["name"]):
    m = x["name"] == n
    above += x["fail"][m].sum() > x["high"][m].sum()
    patch, basis = re.match(r"d5_at_(q\d_\d)_([XZ])", n).groups()
    rows.append([rf"\texttt{{{patch.replace('_', ',')}}}", f"${basis}$", f"{x['low'][m].sum():.1f}", f"{x['high'][m].sum():.1f}", x["fail"][m].sum(), f"{tail(x['high'][m], x['fail'][m].sum()):.3f}"])
rows.append([r"\textbf{all}", "", f"{x['low'].sum():.1f}", macro["FreshHigh"], k, f"${macro['FreshP']}$"])
first = [l.split(" & ", 2) for l in (OUT / "tab_chip.tex").read_text().split("\n") if l]
table("chip", [[a, b, rest.removesuffix(r" \\"), *q[2:]] for (a, b, rest), q in zip(first, rows)])
macro["FreshAbove"] = int(above)
rate = 5797 / 200000
from statistics import NormalDist
crit = next(j for j in range(k - 100, k + 300) if tail(x["high"], j) < 1e-3)
macro["FreshCrit"] = crit
print("power of the second sample at the rate of the 200,000 shots", 1 - NormalDist().cdf((crit - 0.5 - rate * 16000) / math.sqrt(16000 * rate * (1 - rate))))

# ---- all odd-numbered shots (results/reference/odd/test.py wrote result.txt)
R = [l.split() for l in (RES / "odd/result.txt").read_text().splitlines()]
one = next(l for l in R if l[0] == "all")
v = {one[i]: float(one[i + 1]) for i in range(4, len(one) - 1, 2)} | {"shots": int(one[1])}
no = next(l for l in R if l[0] == "without-dataset")
ex = [l for l in R if l[0] == "experiment"]
bl = max(((float(l[3]), int(l[1])) for l in R if l[0] == "block"))
z = (v["failures"] - v["upper"]) / v["sd"]
macro |= dict(OddShots=num(v["shots"]), OddOpen=num(int(v["open"])), OddFail=num(int(v["failures"])), OddLow=num(math.floor(v["lower"])), OddHigh=num(math.ceil(v["upper"])), OddP=sci(v["p"]),
              OddOver=f"{100 * (v['failures'] / v['upper'] - 1):.0f}", OddZ=f"{z:.1f}", OddAbove=sum(int(l[7]) > float(l[5]) for l in ex), OddNoFail=num(int(no[3])), OddNoHigh=num(math.ceil(float(no[5]))),
              OddNoP=sci(float(no[7])), OddBlock=num(bl[1]), OddRatio=f"{bl[0]:.2f}", OddZDrift=f"{z / math.sqrt(max(bl[0], 1)):.1f}")
macro["OddHours"] = f"{sum(float(l[4]) for l in R if len(l) > 2 and l[2] == 'core'):.0f}"
table("odd", [["below 0.001" if a == "0" else "above 0.3" if float(b) > 1 else f"{a} to {b}", num(int(n)), num(float(q)), num(float(u)), num(int(f)), f"{int(f) / float(q):.2f}"] for _, a, b, _, n, _, q, _, u, _, f in (l for l in R if l[0] == "risk")])

B = {int(l.split()[1]): l.split() for l in (RES / "odd/result_blocks.txt").read_text().splitlines()}
macro |= dict(BlockPa=sci(float(B[1000][12])), BlockPb=sci(float(B[5000][12])), BlockPc=sci(float(B[10000][12])), BlockPos=B[10000][14], BlockN=B[10000][3])
assert B[25000][14] == B[25000][3] == "16"

# ---- exact contraction
viol = agree = shots = 0
width, opens = 1.4e-3, []
for f in sorted((RES / "exact").glob("*.exact")):
    c = certs[5][[e.name for e in sets[5]].index(f.stem)]
    runs = {}
    for l in f.read_text().splitlines():
        i, a, b = l.split()
        runs.setdefault(int(i), []).append([float.fromhex(a), float.fromhex(b)])
    for i, v in runs.items():
        lo = np.array(v[0])
        hi = np.array(v[1]) if len(v) > 1 else lo * (1 + width)
        K = np.array([c.mass_0[i], c.mass_1[i]]); C = np.array([c.charge_0[i], c.charge_1[i]])
        shots += 1
        viol += bool((lo > K + C).any() or (hi < K * (1 - 1e-9)).any())
        sure = lo[0] > hi[1] or lo[1] > hi[0]
        if c.certified[i]:
            agree += sure and int(lo[1] > hi[0]) == c.decision[i]
        else:
            w = int(lo[1] > lo[0])
            opens.append((f.stem, i, sure, w, int(c.decision[i]), lo.max() / lo.sum()))
print("exact, open shots:", opens)
macro |= dict(ExactShots=shots - len(opens), ExactViol=viol, ExactAgree=agree)

# ---- the proven program
done = {}
for f in sorted((RES / "recheck").glob("d*.txt")):
    for l in f.read_text().splitlines():
        if l[0] != "#":
            i, a, word, ms = l.split()
            done[f.name.split(".")[0], int(i)] = (int(a), word == "proven", float(ms) / 1000)
for d, w in ((5, "Five"), (7, "Seven")):
    v = {k: x for k, x in done.items() if k[0][1] == str(d)}
    ok = [k for k, x in v.items() if x[1]]
    for (n, i) in ok:
        c = certs[d][[e.name for e in sets[d]].index(n)]
        assert c.decision[i] == done[n, i][0]
    t = np.array([x[2] for x in v.values()] or [0])
    macro |= {f"Lean{w}": num(len(ok)), f"LeanTried{w}": num(len(v)), f"LeanMed{w}": f"{np.median(t):.1f}", f"LeanMean{w}": f"{t.mean():.1f}", f"LeanHours{w}": f"{t.sum() / 3600:.1f}"}

macro["LeanRestSeven"] = num(int(cert[7].certified.sum()) - sum(k[0][1] == "7" and x[1] for k, x in done.items()))

# ---- risk limits proven in Lean
low5 = {(e.name, int(i)): l for e, c, k in zip(sets[5], certs[5], range(8)) for i, l in zip(c.shot, low[1000 * k:1000 * k + 1000])}
risk, ms, bad = {}, 0, 0
for f in sorted((RES / "risk").glob("d5*.txt")):
    for l in f.read_text().splitlines():
        if l[0] != "#":
            i, a, u, t = l.split(); key = f.name.split(".")[0], int(i); ms += int(t)
            assert int(a) == certs[5][[e.name for e in sets[5]].index(key[0])].decision[int(i)]
            risk[key] = min(risk.get(key, 1), int(u) / 10 ** 12 if u != "none" else 1); bad += risk[key] < low5[key] - 1e-12
v = np.array([math.nextafter(x, 1) for x in risk.values()])
print("Lean risk limits below the C++ lower limit:", bad); assert bad == 0
macro |= dict(RiskShots=num(len(risk)), RiskHours=f"{ms / 3.6e6:.0f}", RiskHigh=f"{math.ceil(v.sum() * 10) / 10:.1f}", RiskP=sci(tail(v, own[5])))

# ---- calibration on 400,000 shots with refitted rates (older run)
text = (RES / "calibration/result.txt").read_text()
cls = [[float(x) for x in re.findall(r"[\d.]+", l)] for l in text.splitlines() if re.match(r"0\.\d{4}-", l)]
merged = {"below 0.001": cls[:2], "0.001 to 0.01": cls[2:3], "0.01 to 0.05": cls[3:4], "0.05 to 0.1": cls[4:5], "0.1 to 0.2": cls[5:6], "0.2 to 0.3": cls[6:7], "0.3 to 0.5": cls[7:10]}
# columns: from, to, shots, predicted, counted, ratio, and the same for the model
lines = "i chip model chiperr modelerr\n"
for i, r in enumerate(merged.values()):
    s = np.sum(r, 0)
    a, b = s[4] / s[3], s[8] / s[7]
    lines += f"{i} {a:.3f} {b:.3f} {1.96 * a / s[4] ** .5:.3f} {1.96 * b / s[8] ** .5:.3f}\n"
write("fig_calibration.dat", lines)

# ---- gap against distance (older run)
rows = []
for d in (3, 5, 7):
    for l in (RES / "cause/result_scan.txt").read_text().splitlines():
        m = re.match(rf"d{d} +(\d+) +(\d+) \|[^|]*\| +([\d.]+) +([\d.]+) \| ([\d.]+) \[([\d.]+), ([\d.]+)\]", l)
        if m and m[1] == "10":
            shots = int(m[2]) * 50000
            rows.append([d, m[2], num(shots), m[3], m[4], f"{m[5]} [{m[6]}, {m[7]}]"])
per = re.findall(r"ratio of slopes ([\d.]+)", (RES / "cause/result_scan.txt").read_text())
table("distance", [r + [p] for r, p in zip(rows, per)])

# ---- long shots
n = [l.split()[5] for f in (RES / "long_shots").glob("U7*") for l in f.read_text().splitlines()]
macro |= dict(LongShots=len(n), LongCert=n.count("1"))

write("numbers.tex", "".join(rf"\newcommand{{\{k}}}{{{v}}}" + "\n" for k, v in sorted(macro.items())))
for k, v in sorted(macro.items()):
    print(k, v)
