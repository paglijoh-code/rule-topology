#!/usr/bin/env python3
"""diag92.py : T92 diagnostic for walls where bridge92.py finds rows with no single-insertion partner.
  nice .venv/bin/python -I m11/t92_bridge/diag92.py i K B Q [A D]
For each source row a of the last super-round with no valid single insertion, over all shifts v in the allowed
range: c = first d with y != x, d0 = least d with y(e+B) = x(e) beyond; reports the best (smallest) d0 - c, whether a
two-step form holds (y(e+B1) = x(e) on [c, d0) for some 0 < B1 < B, Q | B1), and the position of the row in its gap.
Prints one JSON line; writes nothing."""
import sys, os, json, collections
import numpy as np
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H)
import bridge92 as b
i, K, B, Q = [int(x) for x in sys.argv[1:5]]; r = [int(x) for x in sys.argv[5:]]
A, D = (r + [110000, 7000])[:2]
S, n = b.C.ff.walls()[i]
pp = b.prod.path(list(S), n, A, D); R = pp["R"]; mu = pp["mu"]; aF = pp["aF"]; m = pp["m"]
Qmax = min(1260, D // 6); Mb = 0; ar = []; Acut = min(pp["Ac"], len(mu))
for a in range(aF, Acut):
    if mu[a] > Mb:
        if a > aF: ar.append(a)
        Mb = mu[a]
    if Mb + 2 * Qmax + 200 >= D: Acut = a; break
ar = [a for a in ar if a < Acut]; N = len(ar); i_s = N - 2 * K - 1
pos = collections.Counter(); kinds = collections.Counter(); ex = []; gapw = collections.Counter()
for j in range(i_s, i_s + K):
    d_lo = ar[j + K] - ar[j]; d_hi = ar[j + 1 + K] - ar[j + 1]
    for a in range(ar[j], ar[j + 1]):
        x = R[a]; best = None; ok = False
        for v in range(d_lo, d_hi + 1):
            y = R[a + v]
            if b.ins_ok(x, y, B, Q): ok = True; break
            mm = np.flatnonzero(y[B:] != x[:D - B]); d0 = int(mm[-1]) + 1 if len(mm) else 0
            df = np.flatnonzero(y != x); c = int(df[0]) if len(df) else D
            if best is None or d0 - c < best[0]: best = (d0 - c, v, c, d0)
        if ok: continue
        w, v, c, d0 = best; y = R[a + v]
        two = [B1 for B1 in range(Q, B, Q) if w > 0 and (y[c + B1:d0 + B1] == x[c:d0]).all()]
        per = [q for q in (Q, n, pp["P"]) if d0 + B + q <= D and not (y[c:d0 + B] ^ y[c + q:d0 + B + q]).any()]
        kinds[("gapneg" if w <= -Q else "short" if w <= 0 else "wide", bool(two), tuple(per))] += 1
        pos[(j - i_s) % 3] += 1; gapw[min(w // 100, 30)] += 1
        if len(ex) < 12: ex.append(dict(a=a, from_start=a - ar[j], to_end=ar[j + 1] - a, v=v, c=c, d0=d0, mu_x=int(mu[a]), mu_y=int(mu[a + v]), two=two[:3]))
print(json.dumps(dict(i=i, S=sorted(S), n=n, K=K, B=B, Q=Q, fails=sum(pos.values()), gap_mod3=dict(pos), kinds={str(k): v for k, v in kinds.items()}, width_hist={str(k): v for k, v in sorted(gapw.items())}, ex=ex)))
