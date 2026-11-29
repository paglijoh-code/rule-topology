"""period240.py N [J1]: per period P (rows a = hP + i), print row i=0, column J=0, rows i=n, n+1, and the blocks (i,J),
1 <= i <= n-1, J >= 1, where the diagonal shift X(a,J) = X(a-1,J-1) fails.  Labels: comb label+3 as base-62 char, '#' non-comb,
'.' = equal to F.  Johnny Paglino, 2026-11-28.  Track T240."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lib240 as Q, numpy as np
n = int(sys.argv[1]); c = Q.consts(n); N, h = c["N"], c["h"]
J1 = int(sys.argv[2]) if len(sys.argv) > 2 else 5 * N
A1 = (2 * n * n + 4 * n) // h * h
X = Q.xblocks(n, A1, J1); F = Q.Fblocks(n, A1, J1); lab = Q.comblabel(n, X); eqF = (X == F).all(-1)
ch = "0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ"
def st(a, js=None): return "".join("." if eqF[a, J] else ("#" if lab[a, J] == -9 else ch[lab[a, J] + 3]) for J in (js or range(J1)))
print("n", n, c)
for P in range(A1 // h):
    a0 = h * P
    col = "".join("#" if lab[a0 + i, 0] == -9 else ch[lab[a0 + i, 0] + 3] for i in range(h))
    viol = [(i, J) for i in range(1, n) for J in range(1, J1) if (X[a0 + i, J] != X[a0 + i - 1, J - 1]).any()]
    rows = sorted(set(i for i, J in viol))
    vs = "; ".join("i=%d J=%d..%d (%d)" % (i, min(J for ii, J in viol if ii == i), max(J for ii, J in viol if ii == i),
                                           sum(1 for ii, J in viol if ii == i)) for i in rows)
    print("P %3d row0 %s\n      rowN %s\n      rowS %s\n      col0 %s\n      viol %s" % (P, st(a0), st(a0 + n), st(a0 + n + 1), col, vs))
