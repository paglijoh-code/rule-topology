"""g4astar277.py NMIN NMAX [AFAC] : a*(n) of G4 = ({2,3,4,n,n+2}, n) for n = 3 mod 6 (T261's definition: first row from which the
settled d-window B = X[:, D0:D0+p) is q-periodic in a).  Same sweep as T257 g4tab.xcells (copied, unchanged logic) but only the
columns [D0, D0+2p) are stored, so larger n fit in memory.  Window A = AFAC*n^2 + 4q rows (default AFAC 3); asserts a* + 2q <= A.
Johnny Paglino, 2026-11-28.  Track T277."""
import sys, time, resource, numpy as np
def xwin(S, n, Amax, Dt, D0):
    Umax = 2 * (Amax - 1) + Dt - 1; Smax = 2 * (Amax - 1) + 2 * (Dt - 1)
    Wd = Smax // 2 + max(S) + 3
    X = np.zeros((Amax, Dt - D0), bool); rows = {}; dd = np.arange(Wd); nz = dd % n != 0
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
        d = np.arange(max(D0, 0) + (u - D0) % 2, min(w, Dt), 2); a = (u - d) // 2
        ok = (a >= 0) & (a < Amax); X[a[ok], d[ok] - D0] = row[d[ok]]
    return X
if __name__ == "__main__":
    af = float(sys.argv[3]) if len(sys.argv) > 3 else 3.0
    for n in range(int(sys.argv[1]), int(sys.argv[2]) + 1, 6):
        t0 = time.process_time(); q = n + 4; p = n * (n + 1) // 2
        A = int(af * n * n) + 4 * q; A = (A // q + 1) * q
        D0 = (int(1.3 * n * (A ** 0.5) * 3) // p + 2) * p
        X = xwin((2, 3, 4, n, n + 2), n, A, D0 + 2 * p, D0)
        per = bool((X[:, :p] == X[:, p:]).all()); B = X[:, :p]
        bad = np.nonzero((B[:-q] != B[q:]).any(1))[0]; ast = int(bad.max()) + 1 if len(bad) else 0
        print("n %d q %d A %d D0 %d p-periodic %s a* %d a*/n^2 %.3f a* mod q %d slabs %d settled-margin %d | %.0fs %.0f MB"
              % (n, q, A, D0, per, ast, ast / n / n, ast % q, ast // q, A - ast, time.process_time() - t0,
                 resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 2**20), flush=True)
        if ast + 2 * q > A: print("   NOT SETTLED in window", flush=True)
