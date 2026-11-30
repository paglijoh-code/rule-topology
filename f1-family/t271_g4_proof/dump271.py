"""dump271.py NMIN NMAX : settled far-field block P (q x p, origin a = 0 mod q, d = 0 mod p) of the TRUE G4 table (T257 g4tab, unchanged;
same window recipe as T262 dump.py), saved to m11/t271_g4_proof/runs/P{n}.npy; then the (c, t1) for which conc.F(., t1, c) == P."""
import sys, os, numpy as np
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(H, "..", "t257_fable_g4")); sys.path.insert(0, H)
from g4tab import xcells, G4
from conc import block
for n in range(int(sys.argv[1]), int(sys.argv[2]) + 1, 6):
    q = n + 4; p = n * (n + 1) // 2
    A = max(40 * q, 2 * n * n + 4 * q); D0 = (int(1.3 * n * (A ** 0.5) * 3) // p + 2) * p; D = D0 + 2 * p
    X = xcells(G4(n), n, A, D); B = X[:, D0:D0 + p]
    assert (X[:, D0:D0 + p] == X[:, D0 + p:D0 + 2 * p]).all()
    bad = np.nonzero((B[:-q] != B[q:]).any(1))[0]
    a0 = (int(bad.max()) // q + 1) * q if len(bad) else 0
    assert a0 + 2 * q <= A, "not settled"
    P = B[a0:a0 + q]; assert (P == B[a0 + q:a0 + 2 * q]).all()
    np.save(os.path.join(H, "runs", "P%d.npy" % n), P)
    T = [(c, t1) for c in range(p // n) for t1 in range(0, q - 1) if (block(n, t1, c) == P).all()]
    astar = int(bad.max()) + 1 if len(bad) else 0                     # T261's a*: first row from which B is q-periodic in a
    Y0 = block(n, 0, 0)
    TR = [(al, be) for al in range(q) for be in range(0, p, n)
          if (np.roll(np.roll(Y0, al, axis=0), be, axis=1) == P).all()]   # P(a, d) = Y0(a - al, d - be)
    print("n", n, "q", q, "p", p, "A", A, "D0", D0, "a0", a0, "a*", astar, "a* mod q", astar % q,
          "| (c, t1) with conc.F(., t1, c) == P:", T, "| (alpha, beta) with P = Y0 translated:", TR, flush=True)
