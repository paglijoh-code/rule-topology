"""fit235.py LOG : exact polynomial fits in M (n = 6M+5) of T0's block counts by k, read from a corner235.py box log.
Fits on the first deg+1 points with exact rationals, then checks every other point.  Johnny Paglino, 2026-11-28.  Track T235."""
import sys, re
from fractions import Fraction as Fr
pts = {}
for line in open(sys.argv[1]):
    m = re.match(r"n=(\d+) .*by k \{1: (\d+), 2: (\d+)\}", line)
    if m: pts[int(m[1])] = (int(m[2]), int(m[3]))
Ms = sorted((n - 5) // 6 for n in pts)
def fit(ys, deg, off):
    """Lagrange fit of degree deg through points off..off+deg, as coefficients c[0..deg] in M."""
    xs = Ms[off:off + deg + 1]; c = [Fr(0)] * (deg + 1)
    for j, xj in enumerate(xs):
        num = [Fr(1)]; den = Fr(1)
        for k, xk in enumerate(xs):
            if k == j: continue
            num = [Fr(0)] + num; num = [num[i] - xk * (num[i + 1] if i + 1 < len(num) else 0) for i in range(len(num))]
            den *= xj - xk
        for i in range(deg + 1): c[i] += ys[xj] * num[i] / den
    return c
for k, deg in ((1, 3), (2, 2)):
    ys = {(n - 5) // 6: pts[n][k - 1] for n in pts}
    for off in range(0, 4):
        c = fit(ys, deg, off); ev = lambda M: sum(ci * M**i for i, ci in enumerate(c))
        bad = [6 * M + 5 for M in Ms if ev(M) != ys[M]]
        print("k=%d degree %d through n = %s: c = %s | misfits at n = %s" % (k, deg, [6 * M + 5 for M in Ms[off:off + deg + 1]],
              [str(x) for x in c], bad))
        if not bad: break
