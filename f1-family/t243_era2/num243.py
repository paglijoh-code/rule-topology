"""num243.py n P0 P1 : numeric block table of X per period, rows i, columns t = J - i from -(n+1) to 2N+2; entries the
comb label, '##' non-comb, ' .' F, blank J < 0.  Exploration only.  Johnny Paglino, 2026-11-28.  Track T243."""
import sys, os
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(H, "../t240_shift"))
import lib240 as Q, numpy as np
n = int(sys.argv[1]); P0, P1 = int(sys.argv[2]), int(sys.argv[3]); N = (n - 1) // 2; h = n + 2; J1 = 5 * N + 5
X = Q.xblocks(n, (P1 + 1) * h, J1); F = Q.Fblocks(n, (P1 + 1) * h, J1); lab = Q.comblabel(n, X)
ts = range(-(n + 1), 2 * N + 3)
for P in range(P0, P1 + 1):
    print("== n %d P %d s %d b %d" % (n, P, P - N + 1, 3 * N + 1 - P))
    print("  t " + "".join("%3d" % t for t in ts))
    for i in range(h):
        a = P * h + i; row = ""
        for t in ts:
            J = t + i
            if J < 0: row += "   "
            elif (X[a, J] == F[a, J]).all(): row += "  ."
            elif lab[a, J] == -9: row += " ##"
            else: row += "%3d" % lab[a, J]
        print("%3d " % i + row)
