"""g4astar2_277.py NMIN NMAX : a*(n) of G4 as g4astar277.py, but rows of the d-window [D0, D0+2p) are kept in a ring buffer of
p+q+4 rows, so memory is O(p^2) instead of O(A p).  Window A = afac(n) n^2 + 4q with afac = 1.2 (0.19 + 0.031 n) + 0.3
(the T277 extrapolation of a*/n^2, plus margin); a* + 2q <= A is asserted.  Same sweep as T257 g4tab.xcells.
Johnny Paglino, 2026-11-28.  Track T277."""
import sys, time, resource, numpy as np
def astar(n, A, D0):
    S = (2, 3, 4, n, n + 2); q = n + 4; p = n * (n + 1) // 2; Dt = D0 + 2 * p
    Umax = 2 * (A - 1) + Dt - 1; Smax = 2 * (A - 1) + 2 * (Dt - 1)
    Wd = Smax // 2 + max(S) + 3; rows = {}; dd = np.arange(Wd); nz = dd % n != 0
    R = p + q + 4; buf = np.zeros((R, 2 * p), bool); last_bad = -1; per = True; done = -1
    for u in range(Umax + 1):
        w = min(u, Smax - u) + 1
        bad = np.zeros(Wd, bool)
        for s in S:
            if u - s < 0: continue
            pr = rows[u - s]
            bad[:Wd - s] |= pr[s:]; bad[s:] |= pr[:Wd - s]; bad[:s] |= pr[s:0:-1][:s]
        row = ((dd - u) % 2 == 0) & nz & (dd <= u) & ~bad
        row[w:] = False
        rows[u] = row; rows.pop(u - max(S) - 1, None)
        d = np.arange(D0 + (u - D0) % 2, min(w, Dt), 2); a = (u - d) // 2
        ok = (a >= 0) & (a < A); buf[a[ok] % R, d[ok] - D0] = row[d[ok]]
        x = u - D0 - 2 * p + 1                               # row x/2 is complete after this u
        if x >= 0 and x % 2 == 0 and x // 2 < A:
            a0 = x // 2; done = a0; B = buf[a0 % R]
            per &= bool((B[:p] == B[p:]).all())
            if a0 >= q and (buf[(a0 - q) % R, :p] != B[:p]).any(): last_bad = a0 - q
            buf[(a0 - q - 1) % R] = False if a0 - q - 1 >= 0 else buf[(a0 - q - 1) % R]   # free the slot (reused by row a0-q-1+R)
    return last_bad + 1, per, done
if __name__ == "__main__":
    for n in range(int(sys.argv[1]), int(sys.argv[2]) + 1, 6):
        t0 = time.process_time(); q = n + 4; p = n * (n + 1) // 2
        af = 1.2 * (0.19 + 0.031 * n) + 0.3; A = int(af * n * n) + 4 * q; A = (A // q + 1) * q
        D0 = (int(1.3 * n * (A ** 0.5) * 3) // p + 2) * p
        ast, per, done = astar(n, A, D0)
        print("n %d q %d A %d D0 %d rows-done %d p-periodic %s a* %d a*/n^2 %.3f a* mod q %d slabs %d margin %d | %.0fs %.0f MB"
              % (n, q, A, D0, done + 1, per, ast, ast / n / n, ast % q, ast // q, A - ast, time.process_time() - t0,
                 resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 2**20), flush=True)
        if ast + 2 * q > A: print("   NOT SETTLED in window", flush=True)
