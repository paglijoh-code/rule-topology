"""truetab230.py NLIST KMAX [JX] : [computed] the TRUE F1 table X (rule from u = 0, reflection at d = 0, no window, no zgen)
against T228's round fields Gamma_k (lib228.gamcode), k = 1..KMAX.  Johnny Paglino, 2026-11-28.  Track T230.
Blocks (a, J), d in [nJ, nJ+n), 0 <= J < Jmax = N*KMAX + h + 3n (+JX), 0 <= a < Amax = a_f(KMAX) + Jmax + 2h.
X is built row by row in u with the exact cone width min(u, Smax - u) (Smax = max u + d of the target blocks), so every target
block is exact.  Per k it prints
  Dom_k  = {q_{k-1} >= -2, q_k <= 0} (a >= 0): blocks, mismatches X != Gamma_k, and the least a - J of a mismatch;
  B(k)   = {q_{k-1} = -2}: blocks, mismatches;
  the corner: last row a containing a block that is not Gamma_k for any k (closest round), for orientation."""
import sys, os, time, resource
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(H, "../t228_round"))
import numpy as np, lib228 as L

def truetab(n, Amax, Jmax):
    S = (1, 2, n, n + 1); Dt = n * Jmax
    Umax = 2 * (Amax - 1) + Dt - 1; Smax = 2 * (Amax - 1) + 2 * (Dt - 1)
    Wd = Smax // 2 + n + 3
    code = np.zeros((Amax, Jmax), np.int64)
    rows = {}; dd = np.arange(Wd)
    for u in range(Umax + 1):
        w = min(u, Smax - u) + 1
        bad = np.zeros(Wd, bool)
        for s in S:
            if u - s < 0: continue
            pr = rows[u - s]
            bad[:Wd - s] |= pr[s:]; bad[s:] |= pr[:Wd - s]; bad[:s] |= pr[s:0:-1][:s]
        row = ((dd - u) % 2 == 0) & (dd % n != 0) & (dd <= u) & ~bad
        row[w:] = False
        rows[u] = row
        if u - n - 1 in rows: del rows[u - n - 1]
        d = np.arange(u % 2, min(w, Dt), 2); a = (u - d) // 2
        ok = (a >= 0) & (a < Amax); d = d[ok]; a = a[ok]
        code[a, d // n] |= row[d].astype(np.int64) << (d % n)
    return code

def run(n, KMAX, JX=0):
    t0 = time.process_time(); N = (n - 1) // 2; h = n + 2
    Jmax = N * KMAX + h + 3 * n + JX; Amax = L.af_rec(n, KMAX) + Jmax + 2 * h
    C = truetab(n, Amax, Jmax)
    A = np.arange(Amax)[:, None] + 0 * np.arange(Jmax)[None, :]; Jg = 0 * A + np.arange(Jmax)[None, :]
    print("n=%d  Amax=%d Jmax=%d  corner bound n^2-2n-8 = %d  a_f(k), k=0..%d: %s" % (n, Amax, Jmax, n * n - 2 * n - 8, KMAX,
          [L.af_rec(n, k) for k in range(KMAX + 1)]), flush=True)
    anyg = np.zeros(C.shape, bool)
    for k in range(1, KMAX + 1):
        qm = (A - Jg - L.af_rec(n, k - 1) + N - 1) // h; qq = (A - Jg - L.af_rec(n, k) + N - 1) // h
        dom = (qm >= -2) & (qq <= 0)
        g = L.gamcode(n, k, A, Jg); mm = dom & (C != g); anyg |= dom & (C == g)
        band = qm == -2
        aj = (A - Jg)[mm]
        print("  k=%d  Dom_k blocks %d, X != Gamma_k %d (a-J of mismatches in [%s, %s]; rows a in [%s, %s]; J in [%s, %s]) | B(k) blocks %d, mismatches %d"
              % (k, dom.sum(), mm.sum(), aj.min() if len(aj) else "-", aj.max() if len(aj) else "-",
                 A[mm].min() if mm.any() else "-", A[mm].max() if mm.any() else "-", Jg[mm].min() if mm.any() else "-",
                 Jg[mm].max() if mm.any() else "-", band.sum(), (band & (C != g)).sum()), flush=True)
    covered = (A - Jg - L.af_rec(n, KMAX) + N - 1) // h <= 0
    nog = covered & ~anyg
    print("  blocks with a - J <= a_f(KMAX) not equal to any Gamma_k on its Dom_k: %d, last such row a = %s, max a - J = %s"
          % (nog.sum(), A[nog].max() if nog.any() else "-", (A - Jg)[nog].max() if nog.any() else "-"))
    print("  cpu %.1fs  maxrss %.0f MB" % (time.process_time() - t0, resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 2**20), flush=True)
    return C

if __name__ == "__main__":
    KMAX = int(sys.argv[2]); JX = int(sys.argv[3]) if len(sys.argv) > 3 else 0
    for n in map(int, sys.argv[1].split(",")): run(n, KMAX, JX)
