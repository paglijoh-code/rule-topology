import os, numpy as np
H = os.path.dirname(os.path.abspath(__file__))
P = {k: (np.load(os.path.join(H, "pat_w2_%s.npy" % k)), int(open(os.path.join(H, "pat_w2_%s.a0" % k)).read())) for k in ("R", "L", "L2", "Rb", "F")}
def same(p, q):  # equal as space-time patterns up to (time shift, d shift mod Q)?
    (A, a), (B, b) = p, q; out = []
    for t in range(11):
        for s in range(154):
            if all((np.roll(A[(k) % 11], -s) == B[(k + t) % 11]).all() for k in range(11)): out.append((t, s))
    return out
for x in P:
    for y in P:
        if x < y: print(x, y, same(P[x], P[y])[:5])
