#!/usr/bin/env python3
"""win.py : T81 strip defect-window census. Read-only use of m11/t37_product/prod.py.
Run from the repo root:
  nice .venv/bin/python -I m11/t81_as/win.py walls|negs i0 i1 [A D]     (appends to out_win_<g>.jsonl)
  nice .venv/bin/python -I m11/t81_as/win.py one 1,2,5,6 5 [A D]
Q = the multiple of P (<= 1260) with the fewest defects on sampled late rows (the common d-period of the far
field and of the region behind the front; P alone is not enough, e.g. {1,2,5,6}5 has P = 10 and Q = 70). The Q-defects of row a are
D_a = {d : R_a(d) != R_a(d+Q)}; the strip defect set is the union over rows a-m+1..a. f_K(a) = least number of
length-K windows covering the strip defects at d >= K (greedy, exact for intervals on a line).
Reported per K in (Q+8m, 2Q+16m, 4Q+32m): max and mean of f over the quarters of [aF, Acut), histogram on the last half."""
import sys, os, json, time
import numpy as np
H = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(H, "..", "t37_product"))
import prod
C = prod.C

def fcount(pos, K):
    c = 0; i = 0; N = len(pos)
    while i < N:
        c += 1; i = int(np.searchsorted(pos, pos[i] + K, "left"))
    return c

def bestQ(R, mu, P, rows, Mb, Qmax):
    """multiple of P (<= Qmax) with the fewest Q-defects at d < Mb on the sampled rows; ties to the smaller Q."""
    best = None; W = int(Mb)
    for Q in range(P, Qmax + 1, P):
        c = int((R[rows, :W] ^ R[rows, Q:W + Q]).sum())
        if best is None or c < best[0]: best = (c, Q)
    return best

def bestQ2(R, mu, P, rows, Mb, Qmax):
    """multiple of P (<= Qmax) maximising the number of columns d < Mb that lie in Q-clean runs of length >= Q, summed
    over the sampled rows; ties to the smaller Q. Unlike bestQ this finds the common period when the regions between
    the fronts have different periods (e.g. wall {1,2,5,8,12}12: far field 36, region behind the front 156, Q = 468).
    Returns (covered fraction, Q)."""
    best = None; W = int(Mb)
    for Q in range(P, Qmax + 1, P):
        cov = 0
        for a in rows:
            x = R[a]; cl = ~(x[:W] ^ x[Q:W + Q])
            e = np.flatnonzero(np.diff(np.concatenate([[0], cl.view(np.int8), [0]])))
            L = e[1::2] - e[0::2]; cov += int(L[L >= Q].sum())
        if best is None or cov > best[0]: best = (cov, Q)
    return best[0] / (W * len(rows)), best[1]

def census(S, n, A, D, Qmax=1260):
    t0 = time.process_time()
    pp = prod.path(S, n, A, D); m = pp["m"]
    o = dict(S1=sorted(S), n=n, A=A, D=D, q=pp["q"], aF=pp.get("aF"), P=pp.get("P"), m=m)
    if not pp["q"]: o["cls"] = "window"; return o
    R = pp["R"]; mu = pp["mu"]; aF = pp["aF"]; P = pp["P"]
    Mb = 0; Acut = min(pp["Ac"], len(mu))
    for a in range(aF, Acut):
        Mb = max(Mb, mu[a])
        if Mb + Qmax + 200 >= D: Acut = a; break
    o["Acut"] = Acut; o["Mb"] = int(Mb); res = []
    a0 = max(aF, m)
    rows = np.arange(a0 + (Acut - a0) // 2, Acut, 37)
    c, Q = bestQ(R, mu, P, rows, Mb + 50, Qmax); o["Q"] = Q; o["Qdefects_per_row"] = round(c / len(rows), 1)
    o["P_defects_per_row"] = round(float((R[rows, :int(Mb) + 50] ^ R[rows, P:int(Mb) + 50 + P]).sum()) / len(rows), 1)
    X = R[a0 - m + 1:Acut, :D - Q] ^ R[a0 - m + 1:Acut, Q:]
    for K in (Q + 8 * m, 2 * Q + 16 * m, 4 * Q + 32 * m):
        f = []; wid = []
        for a in range(a0, Acut):
            s = X[a - a0:a - a0 + m].any(axis=0)
            pos = np.nonzero(s)[0]; pos = pos[pos >= K]
            f.append(fcount(pos, K))
        f = np.array(f); L = len(f); qs = [f[i * L // 4:(i + 1) * L // 4] for i in range(4)]
        res.append(dict(Q=Q, K=K, mx=[int(x.max()) if len(x) else -1 for x in qs],
                        mean=[round(float(x.mean()), 3) if len(x) else -1 for x in qs],
                        hist=np.bincount(f[L // 2:], minlength=1).tolist()[:12]))
    o["res"] = res; o["cpu"] = round(time.process_time() - t0, 1)
    return o

if __name__ == "__main__":
    g = sys.argv[1]
    if g == "one":
        S = [int(x) for x in sys.argv[2].split(",")]; n = int(sys.argv[3])
        A = int(sys.argv[4]) if len(sys.argv) > 4 else 100000; D = int(sys.argv[5]) if len(sys.argv) > 5 else 4000
        o = census(S, n, A, D)
        for r in o.pop("res", []): print(r)
        print(o)
    else:
        i0, i1 = int(sys.argv[2]), int(sys.argv[3])
        A = int(sys.argv[4]) if len(sys.argv) > 4 else 100000; D = int(sys.argv[5]) if len(sys.argv) > 5 else 4000
        Lst = C.ff.walls() if g == "walls" else C.ff.negs()
        with open(os.path.join(H, "out_win_%s.jsonl" % g), "a") as f:
            for i in range(i0, i1):
                S, n = Lst[i][0], Lst[i][1]
                o = census(S, n, A, D); o["i"] = i
                f.write(json.dumps(o) + "\n"); f.flush()
                print(i, o["S1"], n, "P", o.get("P"), "Q", o.get("Q"), "Mb", o.get("Mb"), "Acut", o.get("Acut"), [(r["K"], r["mx"], r["hist"]) for r in o.get("res", [])], o.get("cpu"), flush=True)
