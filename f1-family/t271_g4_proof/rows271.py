"""rows271.py n : per row i of runs/P{n}.npy, the offsets e for which the T262 row form matches, and the chain index t."""
import sys, os, numpy as np
H = os.path.dirname(os.path.abspath(__file__))
def rowform(e, n):
    q = n + 4; p = n * (n + 1) // 2; d = np.arange(p); x = (d - e) % p; k = np.minimum(x // q, (n - 5) // 2); y = x - k * q
    L = np.where(k == (n - 5) // 2, q + 6, q)
    return (d % n != 0) & (y % 6 <= 1) & (y < L - 1)
n = int(sys.argv[1]); q = n + 4; p = n * (n + 1) // 2; P = np.load(os.path.join(H, "runs", "P%d.npy" % n))
R = {e: rowform(e, n) for e in range(p)}
for i in range(q):
    t = (i - 1) // 2 if i % 2 else (i - 1 + q) // 2
    E = [e for e in range(p) if (R[e] == P[i]).all()]
    print("i %2d t %2d cells %d e %s  e-(n+9+nt) mod p %s" % (i, t, P[i].sum(), E, [(e - n - 9 - n * t) % p for e in E]))
