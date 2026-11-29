"""front242.py MODE NLIST : the front of the transient rows a < 2Nh of the F1 true table X (item 2 of T240 section 5).
Johnny Paglino, 2026-11-28.  Track T242.  All output is [computed].
 front NLIST   : per n: Y == F on every block J >= 4N+1 of E_n; fs(a) = first block from which row a equals F (J < 5N+5);
                 max fs over rows a < 2m+h (T238: <= 3N+1), over the transient rows a < 2Nh, and the number of rows with
                 fs = 4N+1; X == F on the column J = 4N+1, rows a < 2Nh (hypothesis (F0)).
 heal NLIST [TRIALS] : the strip J >= 4N+1 recomputed from the rule with the true column J = 4N as left boundary, except
                 that the boundary block of ONE transient row a0 is replaced (by F's block, or by a random block).  Reports how
                 many perturbations change the strip at all, and how many of those are healed (strip == F again on the whole
                 period 2N).  A healed perturbation shows that 'X = F on period 2N' does not by itself force the front bound."""
import sys, os, time
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(H, "../t240_shift"))
import numpy as np, lib240 as Q
from lib240 import C, Fform
def front(n):
    t0 = time.process_time(); N = (n - 1) // 2; h = n + 2; m = n + 1; AB, JB = C.boxdims(n)
    A, J = C.grids(AB, JB); ml, kd, K = C.ylab(n, A, J); fl, _ = C.Flab(n, A, J)
    yF = bool(((ml == fl) & (kd == 0))[:, 4 * N + 1:].all())
    A1 = 2 * N * h; X = Q.xblocks(n, A1, JB); F = Q.Fblocks(n, A1, JB); ne = (X != F).any(-1)
    fs = np.where(ne.any(1), JB - np.argmax(ne[:, ::-1], axis=1), 0)
    print("n=%d Y == F on all blocks J >= 4N+1 of E_n: %s | max fs: rows < 2m+h: %d (3N+1 = %d); rows < 2Nh: %d (4N+1 = %d), "
          "attained on %d rows, first at a = %d (period %d) | X == F on column 4N+1, rows < 2Nh: %s | cpu %.1fs maxrss %.0f MB"
          % (n, yF, fs[:2 * m + h].max(), 3 * N + 1, fs.max(), 4 * N + 1, (fs == fs.max()).sum(), int(np.argmax(fs == fs.max())),
             int(np.argmax(fs == fs.max())) // h, not ne[:, 4 * N + 1].any(), time.process_time() - t0, C.mem()), flush=True)
def strip(n, A1, bnd, D0, W):
    """cells d in [D0, D0 + W + (A1 - a)) of rows a < A1 from the rule; reads at d < D0 come from bnd[a, d - (D0 - n - 1)]."""
    S = (1, 2, n, n + 1); rows = []
    for a in range(A1):
        wd = W + (A1 - a); bad = np.zeros(wd, bool)
        for s in S:
            if a - s >= 0: up = rows[a - s][s:s + wd]; bad[:len(up)] |= up
        row = np.zeros(wd, bool); pre = bnd[a]
        for x in range(wd):
            if (D0 + x) % n == 0 or bad[x]: continue
            live = False
            for s in S: live |= bool(row[x - s]) if x >= s else bool(pre[x - s])
            row[x] = not live
        rows.append(row)
    return rows
def heal(n, trials):
    t0 = time.process_time(); N = (n - 1) // 2; h = n + 2; A1 = (2 * N + 1) * h; D0 = n * (4 * N + 1); W = n * N
    Dt = D0 + W + A1 + 2; X = C.xcells(n, A1, Dt)
    a = np.arange(A1)[:, None] + 0 * np.arange(Dt)[None, :]; d = 0 * a + np.arange(Dt)[None, :]; F = Fform.F(a, d, n).astype(bool)
    bnd0 = X[:, D0 - n - 1:D0].copy()
    def diff(rows, lo, hi): return any((rows[a] != F[a, D0:D0 + len(rows[a])]).any() for a in range(lo, hi))
    r0 = strip(n, A1, bnd0, D0, W)
    ok = all((r0[a] == X[a, D0:D0 + len(r0[a])]).all() for a in range(A1))
    rng = np.random.default_rng(242); changed = healed = 0; ex = None
    for tr in range(trials):
        a0 = int(rng.integers(2 * (n + 1) + h, 2 * N * h)); bnd = bnd0.copy()
        if tr % 2 == 0: bnd[a0, 1:] = rng.random(n) < 0.3; bnd[a0, 1 + (-(D0 - n)) % n] = False     # block 4N, residue 0 stays dead
        else: bnd[a0, 1:] = ~bnd[a0, 1:] & (np.arange(D0 - n, D0) % n != 0)
        rows = strip(n, A1, bnd, D0, W)
        if diff(rows, 0, 2 * N * h):
            changed += 1
            if not diff(rows, 2 * N * h, A1): healed += 1; ex = ex or a0
    print("n=%d strip J >= 4N+1 from the rule reproduces X: %s | %d single-block boundary perturbations on transient rows: %d change "
          "the strip, %d of these are healed before period 2N (first healed example: row %s) | cpu %.1fs"
          % (n, ok, trials, changed, healed, ex, time.process_time() - t0), flush=True)
if __name__ == "__main__":
    for n in map(int, sys.argv[2].split(",")):
        front(n) if sys.argv[1] == "front" else heal(n, int(sys.argv[3]) if len(sys.argv) > 3 else 40)
