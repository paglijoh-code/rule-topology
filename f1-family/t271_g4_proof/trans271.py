"""trans271.py : is each true far-field block runs/P{n}.npy a translate of the canonical Y0 = conc.block(n, t1=0, c=0)?
Prints all (alpha, beta) with P(a, d) = Y0(a - alpha, d - beta), 0 <= alpha < q, 0 <= beta < p."""
import os, sys, numpy as np
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H)
from conc import block
for n in range(9, 58, 6):
    q = n + 4; p = n * (n + 1) // 2; P = np.load(os.path.join(H, "runs", "P%d.npy" % n)); Y0 = block(n, 0, 0)
    sol = []
    for al in range(q):
        Ya = np.roll(Y0, al, axis=0)
        for be in range(p):
            if (Ya[:, (np.arange(p) - be) % p] == P).all(): sol.append((al, be, be % n))
    print("n", n, "(alpha, beta, beta mod n):", sol, flush=True)
