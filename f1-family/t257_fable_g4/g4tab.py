"""g4tab.py : true table X of G4 = ({2,3,4,n,n+2}, n) by the u = 2a+d sweep (same rule as corner235.xcells, general S)."""
import numpy as np
def xcells(S, n, Amax, Dt):
    Umax = 2 * (Amax - 1) + Dt - 1; Smax = 2 * (Amax - 1) + 2 * (Dt - 1)
    Wd = Smax // 2 + max(S) + 3
    X = np.zeros((Amax, Dt), bool); rows = {}; dd = np.arange(Wd); nz = dd % n != 0
    for u in range(Umax + 1):
        w = min(u, Smax - u) + 1
        bad = np.zeros(Wd, bool)
        for s in S:
            if u - s < 0: continue
            pr = rows[u - s]
            bad[:Wd - s] |= pr[s:]; bad[s:] |= pr[:Wd - s]; bad[:s] |= pr[s:0:-1][:s]
        row = ((dd - u) % 2 == 0) & nz & (dd <= u) & ~bad
        row[w:] = False
        rows[u] = row
        rows.pop(u - max(S) - 1, None)
        d = np.arange(u % 2, min(w, Dt), 2); a = (u - d) // 2
        ok = (a >= 0) & (a < Amax); X[a[ok], d[ok]] = row[d[ok]]
    return X
def G4(n): return (2, 3, 4, n, n + 2)
