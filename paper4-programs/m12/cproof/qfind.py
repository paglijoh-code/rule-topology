"""qfind.py NAME A D: for late rows, minimal periods of the clean regions of a layer-0 table (tables/NAME.0)."""
import sys, numpy as np
name, A, D = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
R = np.fromfile("tables/%s.0" % name, np.uint8).reshape(A + 1, D).astype(bool)
def runs(r, Q, mn=60):
    c = ~(r[:D - Q] ^ r[Q:]); out = []; s = None
    for i, v in enumerate(np.append(c, False)):
        if v and s is None: s = i
        if not v and s is not None:
            if i - s > mn: out.append((s, i))
            s = None
    return out
for a in (A - 1000, A - 1):
    r = R[a]; print("row", a)
    for Q in range(1, 400):
        rs = runs(r, Q, 2 * Q + 40)
        if rs: print("  Q", Q, rs)
