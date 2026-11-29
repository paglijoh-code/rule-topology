"""cmpA243.py n : compare X on periods N-1 .. 2N with T240's era-A form Psi^A_b (b = 3N+1-P) extended to b > N+1; print
per period the mismatching blocks as (i, t = J - i), grouped by row.  Exploration only.  Johnny Paglino, 2026-11-28."""
import sys, os
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(H, "../t240_shift"))
import lib240 as Q, numpy as np, psiA240 as A
from lib240 import Fform
n = int(sys.argv[1]); N = (n - 1) // 2; h = n + 2; J1 = 5 * N + 5; r = np.arange(n)
X = Q.xblocks(n, h * (2 * N + 1), J1)
for P in range(N - 1, 2 * N + 1):
    b = 3 * N + 1 - P; tot = 0; out = []
    for i in range(h):
        bad = [J - i for J in range(J1) if (X[h * P + i, J] != Fform.comb(np.full(n, A.psiA(n, b, True, i, J)), r, n)).any()]
        tot += len(bad)
        if bad: out.append("i%d:%s" % (i, ",".join(map(str, bad)) if len(bad) < 12 else "%d..%d(%d)" % (min(bad), max(bad), len(bad))))
    print("P %d s %d b %d: %d blocks | %s" % (P, P - N + 1, b, tot, " ".join(out)))
