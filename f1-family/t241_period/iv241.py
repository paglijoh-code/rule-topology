"""iv241.py n PMAX : is every block of X on rows < (PMAX+1)h a union of per-residue intervals (one interval of the
progression r = c mod 3 for each c)?  Exploration.  Johnny Paglino, 2026-11-28.  Track T241."""
import sys, os
H = os.path.dirname(os.path.abspath(__file__))
for p in ("../t235_corner", "../t32_F1wall", "../t228_round", "../t230_base"): sys.path.insert(0, os.path.join(H, p))
import numpy as np, corner235 as C
def ivs(v):
    """per residue class c: (lo, hi) or None if empty, or 'X' if not an interval of the class."""
    out = []
    for c in range(3):
        s = [r for r in range(c, len(v), 3) if v[r]]
        if not s: out.append(None)
        elif s[-1] - s[0] == 3 * (len(s) - 1): out.append((s[0], s[-1]))
        else: out.append("X")
    return out
if __name__ == "__main__":
    n, PM = int(sys.argv[1]), int(sys.argv[2]); h = n + 2; N = (n - 1) // 2; JB = 5 * N + 5
    X = C.xcells(n, (PM + 1) * h, n * (JB + 2)); bad = 0; tot = 0
    for a in range((PM + 1) * h):
        for J in range(JB):
            tot += 1; iv = ivs(X[a, n * J:n * J + n])
            if "X" in iv:
                bad += 1
                if bad <= 40: print("a %d P %d i %d J %d cells %s" % (a, a // h, a % h, J, list(np.nonzero(X[a, n*J:n*J+n])[0])))
    print("n %d blocks %d non-interval %d" % (n, tot, bad))
