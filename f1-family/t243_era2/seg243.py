"""seg243.py n P0 P1 : per row i of each period P, the blocks in diagonal coordinate t = J - i as segments
  [t0..t1] label  (constant label),  [t0..t1] lab0+2k (labels stepping by +2),  F (equal to F),  # (non-comb, cells listed).
Exploration only.  Johnny Paglino, 2026-11-28.  Track T243."""
import sys, os
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(H, "../t240_shift"))
import lib240 as Q, numpy as np
def segs(n, X, F, lab, a, i, J1):
    out = []; cur = None
    for J in range(J1):
        t = J - i
        if (X[a, J] == F[a, J]).all(): k = ("F",)
        elif lab[a, J] == -9: k = ("#", tuple(np.nonzero(X[a, J])[0]))
        else: k = ("C", int(lab[a, J]))
        if cur and k[0] == "F" and cur[0] == "F": cur[2] = t; continue
        if cur and k[0] == "C" and cur[0] in ("C", "S") and k[1] == cur[3] + 2 * (t - cur[2]) and (cur[0] == "S" or cur[2] == cur[1]):
            cur[0] = "S"; cur[2] = t; continue
        if cur and k[0] == "C" and cur[0] == "C" and k[1] == cur[3]: cur[0] = "K"; cur[2] = t; continue
        if cur and k[0] == "C" and cur[0] == "K" and k[1] == cur[3]: cur[2] = t; continue
        if cur: out.append(cur)
        cur = [k[0], t, t, k[1] if k[0] == "C" else (k[1] if k[0] == "#" else None)]
    out.append(cur)
    s = []
    for c in out:
        rng = "%d" % c[1] if c[1] == c[2] else "%d..%d" % (c[1], c[2])
        if c[0] == "F": s.append("%s:F" % rng)
        elif c[0] == "#": s.append("%s:#%s" % (rng, list(c[3])))
        elif c[0] == "S": s.append("%s:%d+2k" % (rng, c[3]))
        else: s.append("%s:%d" % (rng, c[3]))
    return "  ".join(s)
if __name__ == "__main__":
    n = int(sys.argv[1]); P0, P1 = int(sys.argv[2]), int(sys.argv[3]); N = (n - 1) // 2; h = n + 2; J1 = 5 * N + 5
    X = Q.xblocks(n, (P1 + 1) * h, J1); F = Q.Fblocks(n, (P1 + 1) * h, J1); lab = Q.comblabel(n, X)
    print("n %d N %d h %d" % (n, N, h))
    for P in range(P0, P1 + 1):
        print("== P %d s = P-(N-1) = %d b = %d" % (P, P - N + 1, 3 * N + 1 - P))
        for i in range(h): print("%3d  %s" % (i, segs(n, X, F, lab, P * h + i, i, J1)))
