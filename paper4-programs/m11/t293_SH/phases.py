"""phases.py : Q-periodic strip patterns of the clean runs (aligned by d mod Q), and their time period."""
import sys, os
import numpy as np
H = os.path.dirname(os.path.abspath(__file__))
i, Q = int(sys.argv[1]), int(sys.argv[2])
R = np.load(os.path.join(H, "R_w%d.npy" % i)); m = 12 if i == 2 else int(sys.argv[3])
def pat(a, lo):  # strip rows a-m+1..a, residues 0..Q-1 read from columns lo..lo+Q-1 placed at d mod Q
    st = R[a - m + 1:a + 1, lo:lo + Q]; out = np.zeros_like(st)
    out[:, (np.arange(lo, lo + Q)) % Q] = st; return out
def rowpat(a, lo):
    r = R[a, lo:lo + Q]; out = np.zeros_like(r); out[(np.arange(lo, lo + Q)) % Q] = r; return out
# row patterns of the interior at many rows (column 400.. in run, 100 in core-side run)
A = R.shape[0] - 1
ids = {}
seq = []
for a in range(36000, 40000):
    for lo in (30, 400, 560):
        pass
for a in range(36000, 36400):
    k = rowpat(a, 420).tobytes(); seq.append(ids.setdefault(k, len(ids)))
print("distinct row patterns at col 420 over 400 rows:", len(ids))
s = seq
for p in range(1, 200):
    if all(s[j] == s[j + p] for j in range(len(s) - p)): print("time period", p); break
# compare left side of front with right side at a=36000: run [0,212) vs [384,657)
a = 36000
for lo in (30, 60, 400, 480):
    k = rowpat(a, lo).tobytes(); print("a", a, "lo", lo, "row-pattern id", ids.get(k, "new"))
# at which time shift does left pattern equal right pattern
L = rowpat(a, 30)
for b in range(a - 300, a + 300):
    if (rowpat(b, 420) == L).all(): print("left run row a equals interior pattern at row", b)
