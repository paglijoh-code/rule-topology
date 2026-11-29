#!/usr/bin/env python3
"""diag92b.py : T92, look at single rows.  nice .venv/bin/python -I m11/t92_bridge/diag92b.py i K B Q A D a1,a2,..
For each source row a: its record gap, the Q-run structure of the row (maximal intervals where x(e) = x(e+q), q in
{Q} + small divisors), and for each allowed shift v with d0 - c < 2Q the pair (v, c, d0). Writes nothing."""
import sys, os, json
import numpy as np
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H)
import bridge92 as b
i, K, B, Q, A, D = [int(x) for x in sys.argv[1:7]]; rows = [int(x) for x in sys.argv[7].split(",")]
S, n = b.C.ff.walls()[i]
pp = b.prod.path(list(S), n, A, D); R = pp["R"]; mu = pp["mu"]; aF = pp["aF"]
Mb = 0; ar = []
for a in range(aF, min(pp["Ac"], len(mu))):
    if mu[a] > Mb:
        if a > aF: ar.append(a)
        Mb = mu[a]
def runs(x, q, hi):
    eq = (x[:hi] == x[q:hi + q]); out = []; s = None
    for e in range(hi):
        if eq[e] and s is None: s = e
        if not eq[e] and s is not None:
            if e - s >= 24: out.append((s, e + q))
            s = None
    if s is not None: out.append((s, "inf"))
    return out
print("P", pp["P"], "q", pp["q"], "n", n)
for a in rows:
    j = max(t for t in range(len(ar)) if ar[t] <= a); x = R[a]
    d_lo = ar[j + K] - ar[j]; d_hi = ar[j + 1 + K] - ar[j + 1]
    print("row", a, "gap", (ar[j], ar[j + 1]), "from_start", a - ar[j], "to_end", ar[j + 1] - a, "mu", int(mu[a]), "shifts", d_lo, d_hi)
    for q in sorted(set([pp["P"], Q])):
        print("   runs period", q, runs(x, q, int(mu[a]) + 50))
    for v in range(d_lo, d_hi + 1):
        y = R[a + v]
        mm = np.flatnonzero(y[B:] != x[:D - B]); d0 = int(mm[-1]) + 1 if len(mm) else 0
        df = np.flatnonzero(y != x); c = int(df[0]) if len(df) else D
        if d0 - c < 2 * Q and (v in (d_lo, d_hi) or d0 - c < 200): print("   v", v, "c", c, "d0", d0, "mu_y", int(mu[a + v]), "runs_y", runs(y, Q, int(mu[a + v]) + 50))
