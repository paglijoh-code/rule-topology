#!/usr/bin/env python3
"""lag.py : T81 diagnostic for walls where no single Q <= 1260 works. For three late rows and every lag q (multiple of
n, q <= qmax) report the longest interval of q-clean columns below the row's preperiod, to see whether the regions
between fronts are d-periodic with different periods (per-run periods; AS.md s8.4).
Run from the repo root:  nice .venv/bin/python -I m11/t81_as/lag.py i [A D qmax]     (wall index i)"""
import sys, os, json
import numpy as np
H = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(H, "..", "t37_product"))
import prod
i = int(sys.argv[1]); r = [int(x) for x in sys.argv[2:]]; A, D, qmax = (r + [30000, 6000, 1500][len(r):])
S, n = prod.C.ff.walls()[i][:2]
pp = prod.path(S, n, A, D); R = pp["R"]; mu = pp["mu"]; m = pp["m"]
Mb = 0; Acut = min(pp["Ac"], len(mu))
for a in range(pp["aF"], Acut):
    Mb = max(Mb, mu[a])
    if Mb + qmax + 200 >= D: Acut = a; break
out = dict(i=i, S1=sorted(S), n=n, P=pp["P"], Acut=Acut, Mb=int(Mb), rows=[])
for a in (Acut - 1, Acut - 1 - (Acut // 7), Acut - 1 - 2 * (Acut // 7)):
    x = R[a]; W = int(mu[a]); best = []
    for q in range(n, qmax + 1, n):
        cl = ~(x[:W] ^ x[q:W + q]); e = np.flatnonzero(np.diff(np.concatenate([[0], cl.view(np.int8), [0]])))
        if len(e):
            L = e[1::2] - e[0::2]; j = int(L.argmax()); best.append((int(L[j]) , q, int(e[2 * j])))
    best.sort(reverse=True)
    # keep lags that are not multiples of a better lag with a similar run
    keep = []
    for L, q, s in best:
        if L < 3 * q: continue
        if any(q % q2 == 0 and abs(s - s2) < q for (_, q2, s2) in keep): continue
        keep.append((L, q, s))
        if len(keep) >= 6: break
    out["rows"].append(dict(a=a, mu=W, runs=[dict(len=L, lag=q, start=s) for L, q, s in keep]))
print(json.dumps(out))
