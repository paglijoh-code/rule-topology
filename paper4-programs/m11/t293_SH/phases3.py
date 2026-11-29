import sys, os
import numpy as np
H = os.path.dirname(os.path.abspath(__file__))
R = np.load(os.path.join(H, "R_w2.npy")); Q = 154; m = 12
def rowpat(a, lo):
    r = R[a, lo:lo + Q]; out = np.zeros_like(r); out[(np.arange(lo, lo + Q)) % Q] = r; return out.tobytes()
Lset = {rowpat(36000 + k, 30) for k in range(11)}
Rset = {rowpat(36000 + k, 450) for k in range(11)}
print(len(Lset), len(Rset), len(Lset & Rset))
for col in (60, 250, 450, 600):
    s = ""
    prev = None; out = []
    for a in range(34000, 40000):
        p = rowpat(a, col); c = "L" if p in Lset else ("R" if p in Rset else "?")
        if c != prev: out.append((a, c)); prev = c
    print(col, out[:40])
