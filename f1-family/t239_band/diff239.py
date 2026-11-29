"""diff239.py NLIST : blocks where X on rows 3n+4 .. 4n+5 differs from psi238.psi2(a - h, J) (exploration).
Johnny Paglino, 2026-11-28.  Track T239."""
import sys, os
H = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, H)
for p in ("../t238_band1", "../t235_corner", "../t32_F1wall"): sys.path.insert(0, os.path.join(H, p))
import numpy as np, psi238 as P2, corner235 as C, view239 as V, Fform
for n in map(int, sys.argv[1].split(",")):
    N = (n - 1) // 2; h = n + 2; A = 4 * n + 6; JB = 6 * N
    X = C.xcells(n, A, n * JB); r = np.arange(n)
    print("n", n, "N", N)
    for a in range(3 * n + 4, A):
        i = a - 3 * h
        out = []
        for J in range(min(a + 1, JB - 1)):
            v = X[a, n * J:n * J + n]
            if (v != P2.psi2(n, a - h, J)).any():
                out.append("J%d(%s|%s)" % (J, V.desc(n, v, Fform.F(np.full(n, a), n * J + r, n).astype(bool)),
                                          V.desc(n, P2.psi2(n, a - h, J), Fform.F(np.full(n, a), n * J + r, n).astype(bool))))
        print(" a %d i %d (a-3h-... J-off a-2h-N = %d): %s" % (a, i, a - 2 * h - N, " ".join(out)))
