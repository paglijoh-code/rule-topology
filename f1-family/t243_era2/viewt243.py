"""viewt243.py n P0 P1 : block picture of X on periods P0..P1 in diagonal coordinates t = J - i (column t + h), so that
diagonal tracks are vertical.  comb label + 3 as base-62 char, '#' non-comb, '.' X == F, ' ' J < 0.  Exploration only.
Johnny Paglino, 2026-11-28.  Track T243."""
import sys, os
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(H, "../t240_shift"))
import lib240 as Q, numpy as np
n = int(sys.argv[1]); P0, P1 = int(sys.argv[2]), int(sys.argv[3]); N = (n - 1) // 2; h = n + 2
J1 = 5 * N + 5 + h; A1 = (P1 + 1) * h
X = Q.xblocks(n, A1, J1); F = Q.Fblocks(n, A1, J1); lab = Q.comblabel(n, X); eqF = (X == F).all(-1)
ch = "0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ"
print("n", n, "N", N, "h", h, "column = t + h, t = J - i;  marks: | at t = 0, N, 2N")
hdr = "".join("|" if t in (0, N, 2 * N, -N) else " " for t in range(-h, 4 * N))
for P in range(P0, P1 + 1):
    print("== P %d  (P-(N-1) = %d, b = %d)\n     %s" % (P, P - (N - 1), 3 * N + 1 - P, hdr))
    for i in range(h):
        a = P * h + i; s = ""
        for t in range(-h, 4 * N):
            J = t + i
            s += " " if J < 0 else ("." if eqF[a, J] else ("#" if lab[a, J] == -9 else ch[lab[a, J] + 3]))
        print("%3d  %s" % (i, s))
