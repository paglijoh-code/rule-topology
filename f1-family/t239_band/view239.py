"""view239.py n A0 A1 [JMAX] : block map of X with non-comb blocks described as C(m)+{..}-{..} (nearest comb) or F.
Johnny Paglino, 2026-11-28.  Track T239 (exploration only)."""
import sys, os
H = os.path.dirname(os.path.abspath(__file__))
for p in ("../t235_corner", "../t32_F1wall", "../t228_round", "../t230_base"): sys.path.insert(0, os.path.join(H, p))
import numpy as np, Fform, corner235 as C
def desc(n, v, Fv):
    r = np.arange(n)
    if (v == Fv).all(): return "."
    best = None
    for m in range(-3, n - 3):
        c = Fform.comb(np.full(n, m), r, n); dif = np.nonzero(c != v)[0]
        if best is None or len(dif) < len(best[1]): best = (m, dif, c)
    m, dif, c = best
    if not len(dif): return "%d" % m
    return "%d%s" % (m, "".join(("+" if v[x] else "-") + str(x) for x in dif)) if len(dif) <= 3 else "{" + ",".join(map(str, np.nonzero(v)[0])) + "}"
if __name__ == "__main__":
    n, A0, A1 = map(int, sys.argv[1:4]); JB = int(sys.argv[4]) if len(sys.argv) > 4 else C.boxdims(n)[1]
    X = C.xcells(n, A1, n * (JB + 2)); r = np.arange(n)
    for a in range(A0, A1):
        out = [desc(n, X[a, n * J:n * J + n], Fform.F(np.full(n, a), n * J + r, n).astype(bool)) for J in range(JB)]
        k = len(out)
        while k and out[k - 1] == ".": k -= 1
        print("%5d P%d i%2d| " % (a, a // (n + 2), a % (n + 2)) + " ".join(out[:k]))
