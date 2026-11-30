"""g4slabs277.py n : the G4 top layer slab by slab.  For slab s (rows sq..sq+q-1 of the settled d-window), the rows i where slab s
differs from slab s+1, and the cell count of each such row minus the far-field count.  Johnny Paglino, 2026-11-28.  Track T277."""
import sys, os, numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from g4astar277 import xwin
n = int(sys.argv[1]); q = n + 4; p = n * (n + 1) // 2
A = int(3 * n * n) + 4 * q; A = (A // q + 1) * q; D0 = (int(1.3 * n * (A ** 0.5) * 3) // p + 2) * p
B = xwin((2, 3, 4, n, n + 2), n, A, D0 + p, D0)
ns = A // q; far = B[(ns - 1) * q:ns * q].sum(1)
def segs(x):
    out = []; 
    for v in x:
        if out and v == out[-1][1] + 1: out[-1][1] = v
        else: out.append([v, v])
    return " ".join("%d" % a if a == b else "%d-%d" % (a, b) for a, b in out)
for s in range(ns - 1):
    S0 = B[s * q:(s + 1) * q]; S1 = B[(s + 1) * q:(s + 2) * q]
    dif = np.nonzero((S0 != S1).any(1))[0]
    if not len(dif): print("slab %d: settled" % s); break
    dc = S0.sum(1) - far
    print("slab %3d differ at i = %-40s | count - far: %s" % (s, segs(dif.tolist()), segs(np.nonzero(dc)[0].tolist())) + "  vals " +
          ",".join(str(int(v)) for v in dc[dc != 0][:12]))
