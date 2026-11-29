"""pdiff241.py n P0 P1 : for each period P in [P0, P1], list the blocks (i, J) where X(Ph+i, J) != X((P-1)h+i, J), with
descriptions (nearest comb +- cells).  Exploration.  Johnny Paglino, 2026-11-28.  Track T241."""
import sys, os
H = os.path.dirname(os.path.abspath(__file__))
for p in ("../t239_band", "../t235_corner", "../t32_F1wall", "../t228_round", "../t230_base"): sys.path.insert(0, os.path.join(H, p))
import numpy as np, corner235 as C, view239 as V, Fform
if __name__ == "__main__":
    n, P0, P1 = map(int, sys.argv[1:4]); h = n + 2; N = (n - 1) // 2; JB = 5 * N + 5; r = np.arange(n)
    X = C.xcells(n, (P1 + 1) * h, n * (JB + 2))
    for P in range(P0, P1 + 1):
        for i in range(h):
            a = P * h + i; out = []
            for J in range(JB):
                v = X[a, n * J:n * J + n]; w = X[a - h, n * J:n * J + n]
                if (v != w).any():
                    Fv = Fform.F(np.full(n, a), n * J + r, n).astype(bool)
                    out.append("J%d:%s<%s" % (J, V.desc(n, v, Fv), V.desc(n, w, Fv)))
            if out: print("P%d i%2d (a %d) | %s" % (P, i, a, " ".join(out)))
