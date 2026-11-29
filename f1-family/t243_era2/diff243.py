"""diff243.py n P [i0 i1] : X vs psi243.psi2 on one period, per mismatching block: (i, t, J) X label / psi2 label.
Exploration only.  Johnny Paglino, 2026-11-28.  Track T243."""
import sys, os
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H); sys.path.insert(0, os.path.join(H, "../t240_shift"))
import numpy as np, psi243 as Z, lib240 as Q
n = int(sys.argv[1]); P = int(sys.argv[2]); N = (n - 1) // 2; h = n + 2; J1 = 5 * N + 5
i0 = int(sys.argv[3]) if len(sys.argv) > 3 else 0; i1 = int(sys.argv[4]) if len(sys.argv) > 4 else h - 1
X = Z.C.xcells(n, (P + 1) * h, n * J1).reshape((P + 1) * h, J1, n)
def lab(B):
    l = Q.comblabel(n, B[None])[0]
    return str(l) if l != -9 else "#" + "".join("%d," % r for r in np.nonzero(B)[0])
for i in range(i0, i1 + 1):
    out = []
    for J in range(J1):
        x = X[h * P + i, J]; y = Z.psi2(n, P, i, J)
        if (x != y).any(): out.append("t%d(J%d) %s/%s" % (J - i, J, lab(x), lab(y)))
    if out: print("i %d: %s" % (i, "  ".join(out)))
