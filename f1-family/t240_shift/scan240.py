"""scan240.py NLIST : for shifts sigma = (alpha rows, delta blocks) count the blocks of the band region
R = {2m <= a < 2n^2, 0 <= J <= 4N} (source and target both in the array) with X(a+alpha, J+delta) != X(a, J).
Johnny Paglino, 2026-11-28.  Track T240."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lib240 as Q, numpy as np
for n in map(int, sys.argv[1].split(",")):
    c = Q.consts(n); N, h, m = c["N"], c["h"], c["m"]
    A1 = 2 * n * n + 3 * h; J1 = 4 * N + 8
    X = Q.xblocks(n, A1 + 2 * h + 4, J1 + 8); F = Q.Fblocks(n, A1 + 2 * h + 4, J1 + 8)
    nonF = (X != F).any(-1)
    res = []
    for al in range(0, 2 * h + 3):
        for de in range(-4, 5):
            if al == 0 and de == 0: continue
            j0 = max(0, -de); j1 = 4 * N + 1 - max(0, de) + max(0, de)
            src = X[2 * m:2 * n * n, j0:4 * N + 1]; tgt = X[2 * m + al:2 * n * n + al, j0 + de:4 * N + 1 + de]
            nf = nonF[2 * m:2 * n * n, j0:4 * N + 1] | nonF[2 * m + al:2 * n * n + al, j0 + de:4 * N + 1 + de]
            bad = (src != tgt).any(-1)
            res.append((bad.sum() / max(nf.sum(), 1), int(bad.sum()), int(nf.sum()), al, de))
    res.sort()
    print("n=%d N=%d h=%d: best shifts (mismatch fraction of non-F blocks, mismatches, nonF, alpha, delta)" % (n, N, h))
    for r in res[:14]: print("   %.4f %7d %7d  alpha %3d delta %2d" % r)
