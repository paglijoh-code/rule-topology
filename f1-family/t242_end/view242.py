"""view242.py N P0 P1 [J1] : periods P0..P1 of the true table X of F1, per row three strings over blocks J < J1:
X comb labels (label+3 as base-62 char, '#' non-comb), then marks: '*' where X != Y (T230's Y, cellwise), 'b' where
X != Psi^B formula of T240 evaluated at b = 3N+1-P (any b), '.' elsewhere.  Johnny Paglino, 2026-11-28.  Track T242.  [computed]"""
import sys, os
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(H, "../t240_shift"))
import numpy as np, lib240 as Q, psiB240 as PB
from lib240 import C
n, P0, P1 = map(int, sys.argv[1:4]); N = (n - 1) // 2; h = n + 2
J1 = int(sys.argv[4]) if len(sys.argv) > 4 else 5 * N + 5
A1 = h * (P1 + 1); X = Q.xblocks(n, A1, J1); lab = Q.comblabel(n, X)
A, J = C.grids(A1, J1); m, kd, K = C.ylab(n, A, J); Y = C.cells_of(n, m, kd); T0 = (X != Y).any(-1)
ch = "0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ"
for P in range(P0, P1 + 1):
    b = 3 * N + 1 - P; print("period %d b %d (N=%d)" % (P, b, N))
    for i in range(h):
        a = h * P + i
        s = "".join("#" if lab[a, j] == -9 else ch[lab[a, j] + 3] for j in range(J1))
        t = "".join("*" if T0[a, j] else "." for j in range(J1))
        u = "".join("b" if (X[a, j] != PB.cells(n, PB.psiB(n, b, i, j))).any() else "." for j in range(J1))
        k = "".join(str(K[a, j]) for j in range(J1))
        print("%3d %s  %s  %s  %s" % (i, s, t, u, k))
