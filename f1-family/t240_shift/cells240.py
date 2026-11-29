"""cells240.py N P0 P1 : the non-comb blocks of periods P0..P1 (rows hP + i): distinct cell sets with where they occur."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lib240 as Q, numpy as np
n, P0, P1 = map(int, sys.argv[1:4]); c = Q.consts(n); N, h = c["N"], c["h"]; J1 = 5 * N
X = Q.xblocks(n, h * (P1 + 1), J1); lab = Q.comblabel(n, X)
for P in range(P0, P1 + 1):
    d = {}
    for i in range(h):
        for J in range(J1):
            if lab[h * P + i, J] == -9: d.setdefault(tuple(np.nonzero(X[h * P + i, J])[0].tolist()), []).append((i, J - i))
    print("P %d (b = %d)" % (P, 3 * N + 1 - P))
    for k, v in d.items():
        ts = sorted(set(t for i, t in v))
        print("   cells %s : %d blocks, t = J-i in %s, rows %d..%d" % (list(k), len(v), ts[:6], min(i for i, t in v), max(i for i, t in v)))
