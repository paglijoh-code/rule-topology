"""report.py A [W1FILE LASTROW] : per-wall table from data/w*_Q*_A<A>.jsonl (census.py analyze, primary settings and a looser
sensitivity setting). If W1FILE is given, wall 1 is taken from that (longer) run cut at LASTROW instead of its own A<A> file.
Run from the repo root: nice .venv/bin/python -I m11/t296_census/report.py 500000 m11/t296_census/data/w1_Q1050_A2000000.jsonl 500000"""
import sys, os, glob, json, re
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H)
import census as c
A = sys.argv[1]
fs = sorted(glob.glob(os.path.join(H, "data", "w*_Q*_A%s.jsonl" % A)), key=lambda f: int(re.search(r"/w(\d+)_", f).group(1)))
jobs = [(f, 10**12) for f in fs]
if len(sys.argv) > 3: jobs = [(sys.argv[2], int(sys.argv[3])) if "/w1_" in f else (f, l) for f, l in jobs]
cls = ["core", "edge", "moving", "short", "transient", "stationary"]
print("| wall | Q | rows | samples | Mbar end | clusters: " + "/".join(cls) + " | segments: " + "/".join(cls) + " | stationary, primary (D=12, 2000 rows) | stationary, loose (D=24, 1000 rows) | of primary: defect-like (no column period) | longest still run, non-core non-edge segment | cell-level: persistent free intervals (tracks / longest life) |")
print("|---|---|---|---|---|---|---|---|---|---|---|---|")
allj = []
for f, last in jobs:
    o = c.summarize(f, last_row=last); l = c.summarize(f, 1000, 24, last_row=last)
    allj.append(dict(primary=o, loose=l))
    fmt = lambda d: "/".join(str(d["counts"].get(k, 0)) for k in cls)
    ns = lambda x: "%d cl, %d seg" % (len(x["clusters"]["stationary"]), len(x["segments"]["stationary"]))
    rows = min(last, o["A"]) if o["stop"] == "A" else o["Acut"]
    pf = o.get("persistent_free"); pfs = "n/a" if pf is None else "%d / %d" % (len(pf), max([t["last"] - t["first"] for t in pf] or [0]))
    print("| %d | %d | %d (%s) | %d | %d | %s | %s | %s | %s | %d | %d | %s |" % (o["i"], o["Q"], rows, o["stop"], o["n_samples"], o["Mb_end"],
          fmt(o["clusters"]), fmt(o["segments"]), ns(o), ns(l), o["segments"]["stationary_defectlike"], o["segments"]["max_still_other"], pfs))
json.dump(allj, open(os.path.join(H, "data", "summary_%s.json" % A), "w"))
