#!/usr/bin/env python3
"""summ.py : T292 summary of out_scan.jsonl (runs with A >= 400000, latest per (wall, Q, A)) -> summ.md and summ.json.
Per run: delta_max per eighth, cluster-count max per eighth, rows at which the cluster count first reaches each value,
fits of the eighth maxima (last 6 eighths) by  log: alpha + beta ln a,  power: alpha a^gamma,  saturating: alpha - beta / sqrt(a)
(least squares, RMSE reported), and a verdict:
  flat          last four eighths: delta_max within 1% and cluster max not rising;
  growing (...) not flat and the best fit has an RMSE < 1/2 of the others (the named one) and the last increment > 0;
  inconclusive  otherwise.
Run: .venv/bin/python -I m11/t292_nfscan/summ.py"""
import json, os, sys
import numpy as np
H = os.path.dirname(os.path.abspath(__file__)); runs = {}
for l in open(os.path.join(H, "out_scan.jsonl")):
    o = json.loads(l)
    if o["A"] >= 400000 and o["stop"] in ("A",): runs[(o["i"], o["Q"], o["A"])] = o
def fits(x, y):
    x = np.asarray(x, float); y = np.asarray(y, float); r = {}
    for nm, X, tr in (("log", np.log(x), lambda p: p[0] + p[1] * np.log(x)), ("sat", x ** -0.5, lambda p: p[0] + p[1] * x ** -0.5)):
        p = np.polyfit(X, y, 1)[::-1]; r[nm] = (float(np.sqrt(np.mean((y - (p[0] + p[1] * X)) ** 2))), [round(float(v), 3) for v in p])
    g, c = np.polyfit(np.log(x), np.log(np.maximum(y, 1)), 1); r["power"] = (float(np.sqrt(np.mean((y - np.exp(c) * x ** g) ** 2))), [round(float(np.exp(c)), 3), round(float(g), 3)])
    return r
out = []; md = ["| wall | Q | A | delta_max by eighth | cluster max by eighth | first row of cluster count v | Mbar end | verdict | fit RMSE log/power/sat |", "|---|---|---|---|---|---|---|---|---|"]
for k in sorted(runs):
    o = runs[k]; e = [x for x in o["eighths"] if x]
    dm = [x["dmax"] for x in e]; cm = [x["cmax"] for x in e]; mid = [(x["rows"][0] + x["rows"][1]) / 2 for x in e]
    f = fits(mid[-6:], dm[-6:]); last4 = dm[-4:]
    flat = (max(last4) - min(last4)) <= 0.01 * max(last4) and cm[-1] <= cm[-4]
    if flat: v = "delta flat"
    else:
        rm = {nm: f[nm][0] for nm in f}; b = min(rm, key=rm.get); oth = [rm[q] for q in rm if q != b]
        v = "delta grows (fit: %s)" % {"log": "log", "power": "power", "sat": "saturating"}[b] if rm[b] < 0.5 * min(oth) and dm[-1] > dm[-2] else "inconclusive"
    cr = cm[-1] > cm[0] and cm[-1] > cm[-4]
    d = dict(i=o["i"], Q=o["Q"], A=o["A"], dmax=dm, cmax=cm, first=o["cluster_first_row"], Mbar=o["Mbar_at_eighth_ends"], verdict=v, cluster_rising_last4=bool(cm[-1] > cm[-4]),
             fit={q: [round(f[q][0], 2)] + f[q][1] for q in f}, cpu=o["cpu"], rss=o["rss_mb"], P_check=o["P_check"], P=o["P"], delta_max_all=o["delta_max_all"])
    out.append(d)
    md.append("| %d | %d | %d | %s | %s | %s | %s | %s | %.1f / %.1f / %.1f |" % (o["i"], o["Q"], o["A"], "/".join("%g" % x for x in dm), "/".join("%g" % x for x in cm),
              " ".join("%s:%s" % (a, b) for a, b in o["cluster_first_row"].items()), o["Mbar_at_eighth_ends"][-1], v, f["log"][0], f["power"][0], f["sat"][0]))
open(os.path.join(H, "summ.md"), "w").write("\n".join(md) + "\n"); json.dump(out, open(os.path.join(H, "summ.json"), "w"), indent=0)
print("\n".join(md))
