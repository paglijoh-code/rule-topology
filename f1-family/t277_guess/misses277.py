"""misses277.py DL.pkl TRAIN HELD : where a guessed list fails on held-out n (by residue class, row class, n)."""
import sys, os, pickle
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H)
import f1corner277 as F, guess277 as G, numpy as np
from collections import Counter
DL = pickle.load(open(sys.argv[1], "rb")); held = [int(x) for x in sys.argv[2].split(",")]
D = F.data(held); byn = Counter(); tot = 0
for cls, d in sorted(D.items()):
    sel = np.arange(len(d.M)); w, ok = G.apply(DL[cls], d, sel); c = Counter()
    for i in sel[~ok]:
        n = int(d.n[i]); a = int(d.a[i]); rc = "TOP" if a < n else "RN" if a == n else "RS" if a == n + 1 else "BOT"
        c[rc] += 1; byn[n] += 1
    tot += int((~ok).sum())
    if c: print(cls, dict(c), "examples (n,a,J,rule):", [(int(d.n[i]), int(d.a[i]), int(d.J[i]), int(w[i])) for i in sel[~ok][:6]])
print("misses by n:", dict(sorted(byn.items())), "total", tot)
