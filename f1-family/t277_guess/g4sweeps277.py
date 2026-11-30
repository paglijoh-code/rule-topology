"""g4sweeps277.py NMIN NMAX : G4 top layer, total cell deficit per slab D(s) = sum over the slab of (row count - far-field row count),
and its first differences grouped into runs of equal value: each run of constant slope is one drift phase ('sweep').
Johnny Paglino, 2026-11-28.  Track T277."""
import sys, os, numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from g4astar277 import xwin
for n in range(int(sys.argv[1]), int(sys.argv[2]) + 1, 6):
    q = n + 4; p = n * (n + 1) // 2
    A = int(3.2 * n * n) + 4 * q; A = (A // q + 1) * q; D0 = (int(1.3 * n * (A ** 0.5) * 3) // p + 2) * p
    B = xwin((2, 3, 4, n, n + 2), n, A, D0 + p, D0); ns = A // q
    far = B[(ns - 1) * q:ns * q].sum(1)
    D = [int((B[s * q:(s + 1) * q].sum(1) - far).sum()) for s in range(ns)]
    last = max(s for s in range(ns) if D[s] != 0) if any(D) else -1
    dD = np.diff(D[:last + 2]); runs = []
    for v in dD.tolist():
        if runs and runs[-1][0] == v: runs[-1][1] += 1
        else: runs.append([v, 1])
    long = [(v, c) for v, c in runs if c >= 4]
    print("n %d q %d slabs-to-settle %d D(0) %d | phases of constant slope (slope x length, length >= 4): %s"
          % (n, q, last + 1, D[0], " ".join("%dx%d" % (v, c) for v, c in long)), flush=True)
