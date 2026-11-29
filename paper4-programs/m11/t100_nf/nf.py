#!/usr/bin/env python3
"""nf.py : T100 direct test of (NF) on a wall, by counting defect columns (NF.md s1, s4). Read-only use of
m11/t37_product/prod.py and m11/t81_as/win.py (bestQ2).
For Q (default: win.bestQ2 as in asim.py; or a list given on the command line) and every strip
Sigma_a = rows a-m+1..a:   delta_Q(a) = #{d : some row of the strip has x(d) != x(d+Q)}   (all d >= 0),
and the clusters of the defect set at spacing Lam = 2Q + 8m (a new cluster starts after a gap > Lam):
their number, the width of the first (core) cluster and the largest width of a later one.
Reported: max / min / mean per quarter of the rows [a0, Acut).
Run from the repo root:  nice .venv/bin/python -I m11/t100_nf/nf.py i [A D [Q1,Q2,...]]      (wall index i)"""
import sys, os, json, time
import numpy as np
H = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(H, "..", "t37_product")); sys.path.insert(0, os.path.join(H, "..", "t81_as"))
import prod, win

def run(i, A, D, Qs=None):
    t0 = time.process_time()
    S, n = prod.C.ff.walls()[i][:2]
    pp = prod.path(S, n, A, D); R = pp["R"]; mu = pp["mu"]; m = pp["m"]; aF = pp["aF"]; P = pp["P"]
    Qmax = min(1260, D // 6)
    Mb = 0; Acut = min(pp["Ac"], len(mu))
    for a in range(aF, Acut):
        Mb = max(Mb, mu[a])
        if Mb + 2 * Qmax + 200 >= D: Acut = a; break
    a0 = max(aF, m) + m; rows = np.linspace(a0 + (Acut - a0) // 2, Acut - 1, 40).astype(int)
    cov, Qb = win.bestQ2(R, mu, P, rows, Mb, Qmax)
    o = dict(i=i, S1=sorted(S), n=n, m=m, A=A, D=D, P=P, aF=aF, Acut=Acut, Mb=int(Mb), Q_best=Qb, Qcov=round(cov, 3), res=[])
    W = int(Mb) + 60
    L4 = [a0 + (Acut - a0) * k // 4 for k in range(5)]
    for Q in (Qs or [Qb, P]):
        if W + Q > D: continue
        Lam = 2 * Q + 8 * m
        dl = np.zeros(Acut, np.int32); nc = np.zeros(Acut, np.int32); w0 = np.zeros(Acut, np.int32); w1 = np.zeros(Acut, np.int32)
        for a in range(a0, Acut):
            st = R[a - m + 1:a + 1]
            pos = np.flatnonzero((st[:, :W] ^ st[:, Q:W + Q]).any(axis=0))
            dl[a] = len(pos)
            if len(pos):
                br = np.flatnonzero(np.diff(pos) > Lam)
                s = np.concatenate([[0], br + 1]); e = np.concatenate([br, [len(pos) - 1]])
                wd = pos[e] - pos[s] + 1
                nc[a] = len(wd); w0[a] = wd[0]; w1[a] = wd[1:].max() if len(wd) > 1 else 0
        def q4(v, fn): return [round(float(fn(v[L4[k]:L4[k + 1]])), 1) for k in range(4)]
        o["res"].append(dict(Q=Q, Lam=Lam, delta_max=q4(dl, np.max), delta_min=q4(dl, np.min), delta_mean=q4(dl, np.mean),
                             clusters_max=q4(nc, np.max), clusters_mean=q4(nc, np.mean),
                             clusters_hist_last_quarter=np.bincount(nc[L4[3]:L4[4]]).tolist(),
                             core_width_max=q4(w0, np.max), later_width_max=q4(w1, np.max)))
    Mbq = np.maximum.accumulate(np.asarray(mu[:Acut]))
    o["Mbar_at_quarter_ends"] = [int(Mbq[L4[k] - 1]) for k in range(1, 5)]
    o["cpu"] = round(time.process_time() - t0, 1)
    return o

if __name__ == "__main__":
    i = int(sys.argv[1]); A = int(sys.argv[2]) if len(sys.argv) > 2 else 110000; D = int(sys.argv[3]) if len(sys.argv) > 3 else 7000
    Qs = [int(x) for x in sys.argv[4].split(",")] if len(sys.argv) > 4 else None
    o = run(i, A, D, Qs)
    with open(os.path.join(H, "out_nf_walls.jsonl"), "a") as f: f.write(json.dumps(o) + "\n")
    print(json.dumps(o))
