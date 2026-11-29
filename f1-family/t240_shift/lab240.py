"""lab240.py N A0 A1 J1 : comb labels of X (label+3 as a base-62 char, '#' non-comb), a '|' before the first block from which
the row equals F.  Johnny Paglino, 2026-11-28.  Track T240."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lib240 as Q, numpy as np
n, A0, A1, J1 = map(int, sys.argv[1:5]); h = n + 2
X = Q.xblocks(n, A1, J1); F = Q.Fblocks(n, A1, J1); lab = Q.comblabel(n, X); eqF = (X == F).all(-1)
ch = "0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ"
for a in range(A0, A1):
    nf = np.nonzero(~eqF[a])[0]; fs = int(nf[-1]) + 1 if len(nf) else 0
    s = "".join(("|" if J == fs else "") + ("#" if lab[a, J] == -9 else ch[lab[a, J] + 3]) for J in range(J1))
    print("%5d %3d | %s" % (a, a % h, s))
