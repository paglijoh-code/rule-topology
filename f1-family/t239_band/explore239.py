"""explore239.py n A0 A1 : print the block map of the true table X of F1 on rows A0..A1-1 (blocks J < J_B of T230's box),
one char per block: label of the comb C(m) as a base-36-ish symbol, '.' where X = F, '#' where the block is no comb.
Johnny Paglino, 2026-11-28.  Track T239 (exploration only)."""
import sys, os
H = os.path.dirname(os.path.abspath(__file__))
for p in ("../t235_corner", "../t32_F1wall", "../t228_round", "../t230_base"): sys.path.insert(0, os.path.join(H, p))
import numpy as np, Fform, corner235 as C
def labels(n, X, a, JB):
    r = np.arange(n); out = []
    for J in range(JB):
        v = X[a, n * J:n * J + n]
        F = Fform.F(np.full(n, a), n * J + r, n).astype(bool)
        if (v == F).all(): out.append(None); continue
        lab = None
        for m in range(-3, n - 3):
            if (Fform.comb(np.full(n, m), r, n) == v).all(): lab = m; break
        out.append(lab if lab is not None else "#")
    return out
if __name__ == "__main__":
    n, A0, A1 = map(int, sys.argv[1:4]); JB = C.boxdims(n)[1]
    X = C.xcells(n, A1, n * JB)
    for a in range(A0, A1):
        L = labels(n, X, a, JB)
        print("%5d %3d|" % (a, a % (n + 2)) + " ".join("  ." if x is None else ("  #" if x == "#" else "%3d" % x) for x in L))
