"""view240.py N [A0 A1 J1] : print the block picture of X (comb label mod 36 char, '#' non-comb), '.' where X == F."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lib240 as Q, numpy as np
n = int(sys.argv[1]); c = Q.consts(n); N = c["N"]
A0 = int(sys.argv[2]) if len(sys.argv) > 2 else 0; A1 = int(sys.argv[3]) if len(sys.argv) > 3 else 2 * n * n + 4 * n
J1 = int(sys.argv[4]) if len(sys.argv) > 4 else 5 * N
X = Q.xblocks(n, A1, J1); F = Q.Fblocks(n, A1, J1); lab = Q.comblabel(n, X); eqF = (X == F).all(-1)
ch = "0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ"
print("n", n, c)
for a in range(A0, A1):
    s = "".join("." if eqF[a, J] else ("#" if lab[a, J] == -9 else ch[lab[a, J] + 3]) for J in range(J1))
    print("%5d %3d %3d | %s" % (a, a % (n + 1), a % (n + 2), s))
