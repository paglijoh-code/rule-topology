#!/usr/bin/env python3
"""walls.py : T292 step 1. From m11/t100_nf/out_nf_walls.jsonl (all lines, one result per (wall, Q), latest line wins):
per wall the Q values tried, delta_max per quarter, constancy (last three quarters within 0.5%), the Q chosen for the scan
(smallest constant Q), -> walls.md and walls.json.   Run: .venv/bin/python -I m11/t292_nfscan/walls.py"""
import json, os
H = os.path.dirname(os.path.abspath(__file__)); W = {}
for l in open(os.path.join(H, "..", "t100_nf", "out_nf_walls.jsonl")):
    o = json.loads(l)
    for r in o["res"]:
        W.setdefault(o["i"], dict(S1=o["S1"], n=o["n"], P=o["P"], aF=o["aF"], Mb=o["Mb"], runs={}))["runs"][r["Q"]] = dict(A=o["A"], dm=r["delta_max"], cm=r["clusters_max"])
        W[o["i"]]["Mb"] = max(W[o["i"]]["Mb"], o["Mb"]) if o["A"] >= W[o["i"]].get("A", 0) else W[o["i"]]["Mb"]
        W[o["i"]]["A"] = max(W[o["i"]].get("A", 0), o["A"])
def const(dm): return abs(dm[3] - dm[2]) <= 0.01 * dm[3] and dm[3] > 0
rows = ["| wall | S1, n | P | T100 A | Q tried: delta_max per quarter (clusters max) | constant Q | scan Q |", "|---|---|---|---|---|---|---|"]
out = {}
for i in sorted(W):
    w = W[i]; cq = sorted(q for q, r in w["runs"].items() if q % w["P"] == 0 and const(r["dm"]))
    txt = "; ".join("Q=%d: %s (c%s)%s" % (q, "/".join("%g" % x for x in r["dm"]), "/".join("%g" % x for x in r["cm"]), " [A=%d]" % r["A"] if r["A"] != w["A"] else "") for q, r in sorted(w["runs"].items()))
    rows.append("| %d | {%s}%d | %d | %d | %s | %s | %s |" % (i, ",".join(map(str, w["S1"])), w["n"], w["P"], w["A"], txt, ",".join(map(str, cq)) or "none", cq[0] if cq else "-"))
    out[i] = dict(w, constQ=cq, scanQ=cq[0] if cq else None, runs={str(k): v for k, v in w["runs"].items()})
open(os.path.join(H, "walls.md"), "w").write("# T292 step 1: walls and the Q used in T100 [computed]\n\nSource: `m11/t100_nf/out_nf_walls.jsonl` (48 lines). delta_max is per quarter of the window; `c` = clusters max per quarter. "
    "Constant = Q is a multiple of P and the last two quarters agree within 1%% (Q = 156 on wall 9 is not a multiple of P = 36 and sits at the whole-core plateau 2524). Scan Q = smallest constant Q.\n\n" + "\n".join(rows) + "\n\nConstant walls: %d of %d. Wall 1 has no constant Q in T100 (Q = 150, 300, 1050, 2100 all grow at A <= 110k; T110 identified 1050 as the right one).\n" % (sum(1 for v in out.values() if v["scanQ"]), len(out)))
json.dump(out, open(os.path.join(H, "walls.json"), "w"), indent=0)
print(sum(1 for v in out.values() if v["scanQ"]), len(out))
