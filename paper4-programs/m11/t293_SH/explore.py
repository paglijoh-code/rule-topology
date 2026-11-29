"""explore.py : wall table, clean runs of the strip, and the phase in the interior run over time."""
import sys, os, time
import numpy as np
H = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(H, "..", "t37_product"))
import prod
i, A, D, Q = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
S, n = prod.C.ff.walls()[i][:2]; S = sorted(S); m = S[-1]
t0 = time.process_time()
R = prod.C.ff.table(S, n, A, D)
np.save(os.path.join(H, "R_w%d.npy" % i), R)
print("wall", i, S, n, "m", m, "table", R.shape, "cpu", round(time.process_time() - t0, 1))
def runs(a, W):
    st = R[a - m + 1:a + 1]
    bad = (st[:, :W] ^ st[:, Q:W + Q]).any(axis=0)
    pos = np.flatnonzero(bad); out = []; prev = -1
    for p in list(pos) + [W]:
        if p - prev - 1 > 60: out.append((prev + 1, p))
        prev = p
    return out, len(pos)
for a in range(A - 4000, A - 50, 250):
    rr, dl = runs(a, D - Q - 2 * m)
    print(a, dl, rr)
