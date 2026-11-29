import sys, os
import numpy as np
H = os.path.dirname(os.path.abspath(__file__))
R = np.load(os.path.join(H, "R_w2.npy")); Q = 154; m = 12
def rowpat(a, lo):
    r = R[a, lo:lo + Q]; out = np.zeros_like(r); out[(np.arange(lo, lo + Q)) % Q] = r; return out
for a in (36000, 36005):
    L = rowpat(a, 30)
    print(a, "left==right same row", (L == rowpat(a, 450)).all(),
          "matches right at rows", [b for b in range(a - 11, a + 12) if (rowpat(b, 450) == L).all()])
    # spatial shift?
    Rr = rowpat(a, 450)
    print(" spatial shifts s with L(d)=Rr(d+s):", [s for s in range(Q) if (np.roll(Rr, -s) == L).all()])
# far field pattern vs interior
print("far field col 1200 vs interior same row:", (rowpat(36000, 1200) == rowpat(36000, 450)).all(),
      [s for s in range(Q) if (np.roll(rowpat(36000, 1200), -s) == rowpat(36000, 450)).all()],
      [b for b in range(36000 - 30, 36030) if (rowpat(b, 1200) == rowpat(36000, 450)).all()])
