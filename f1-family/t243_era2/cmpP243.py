"""cmpP243.py n : compare X on periods N-1 .. 2N with T241's era-1 form Psi_P (psiP241.psiP) extended to P > N-2; print
per period the mismatching blocks as (i: t = J - i list).  Exploration only.  Johnny Paglino, 2026-11-28.  Track T243."""
import sys, os
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(H, "../t241_period"))
import psiP241 as S, numpy as np
n = int(sys.argv[1]); N = (n - 1) // 2; h = n + 2; J1 = 5 * N + 5
P0 = int(sys.argv[2]) if len(sys.argv) > 2 else N - 1; P1 = int(sys.argv[3]) if len(sys.argv) > 3 else 2 * N
X = S.C.xcells(n, h * (P1 + 1), n * J1).reshape(h * (P1 + 1), J1, n)
for P in range(P0, P1 + 1):
    tot = 0; out = []
    for i in range(h):
        bad = [J - i for J in range(J1) if (X[h * P + i, J] != S.psiP(n, P, i, J)).any()]
        tot += len(bad)
        if bad: out.append("i%d:%s" % (i, ",".join(map(str, bad)) if len(bad) < 14 else "%d..%d(%d)" % (min(bad), max(bad), len(bad))))
    print("P %d s %d: %d blocks | %s" % (P, P - N + 1, tot, " ".join(out)))
