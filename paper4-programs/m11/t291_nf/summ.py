#!/usr/bin/env python3
"""summ.py : summary table of out_pert.jsonl (NOTES.md s3). Run: nice .venv/bin/python -I m11/t291_nf/summ.py"""
import json, os
H = os.path.dirname(os.path.abspath(__file__))
tot = {}
for l in open(os.path.join(H, "out_pert.jsonl")):
    o = json.loads(l); c = o["counts"]; Q = o["Q"]; m = o["m"]; Lam = 2 * Q + 8 * m
    for k, v in c.items(): tot[k] = tot.get(k, 0) + v
    inside = 0; outside = []
    for x in o["nonheal"]:
        cm = x.get("cmp_true_pert")
        if not cm: continue
        a, lo, hi = x["last"]
        if any(cl[0] - Lam <= lo and hi <= cl[1] + Lam for cl in cm[0][2]): inside += 1
        else: outside.append((lo, hi, cm[0][2]))
    print(o["i"], o["S1"], o["n"], "m", m, "Q", Q, "run", o["run"], "mu", o["mu_a0"], "sanity", o["sanity_bad"], c,
          "heal t max/mean", o["t_heal_max"], o["t_heal_mean"], "newcl", o["newclusters"], "ddelta", o["dmax_delta"],
          "nonheal(sampled) inside true zone", inside, "outside", outside, "cpu", o["cpu"])
print("TOTAL", tot)
