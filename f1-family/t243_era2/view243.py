"""view243.py n P0 P1 [J1] : block picture of the true table X of F1 on periods P0..P1 (rows a = P h + i), one line per
row i, comb label + 3 as a base-62 char, '#' non-comb, '.' where X == F.  Also prints, per period, which blocks differ
from the period above (same (i, J)).  Johnny Paglino, 2026-11-28.  Track T243 (exploration only)."""
import sys, os
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(H, "../t240_shift"))
import lib240 as Q, numpy as np
n = int(sys.argv[1]); P0, P1 = int(sys.argv[2]), int(sys.argv[3]); N = (n - 1) // 2; h = n + 2
J1 = int(sys.argv[4]) if len(sys.argv) > 4 else 5 * N + 5
A1 = (P1 + 1) * h
X = Q.xblocks(n, A1, J1); F = Q.Fblocks(n, A1, J1); lab = Q.comblabel(n, X); eqF = (X == F).all(-1)
ch = "0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ"
print("n", n, "N", N, "h", h)
for P in range(P0, P1 + 1):
    print("== P %d (b = 3N+1-P = %d)" % (P, 3 * N + 1 - P))
    for i in range(h):
        a = P * h + i
        s = "".join("." if eqF[a, J] else ("#" if lab[a, J] == -9 else ch[lab[a, J] + 3]) for J in range(J1))
        dif = [J for J in range(J1) if P > 0 and (X[a, J] != X[a - h, J]).any()]
        print("%3d | %s | %s" % (i, s, dif if len(dif) < 30 else "%d blocks" % len(dif)))
