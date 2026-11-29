"""t0region240.py NLIST : where T0 = {X != Y} (T230's reference field Y, base230.ycode) sits relative to the periods covered by
Theorem U (rows 2Nh <= a < (4N-1)h).  Read-only use of t230_base.  Johnny Paglino, 2026-11-28.  Track T240.  [computed]"""
import sys, os, time
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H); sys.path.insert(0, os.path.join(H, "../t230_base"))
import numpy as np, base230 as B
for n in map(int, sys.argv[1].split(",")):
    t0 = time.process_time(); N = (n - 1) // 2; h = n + 2; AB, JB = B.boxsize(n)
    X = B.T.truetab(n, AB, JB); A = np.arange(AB)[:, None] + 0 * np.arange(JB)[None, :]; J = 0 * A + np.arange(JB)[None, :]
    T0 = X != B.ycode(n, A, J); bound = B.L.af_rec(n, 1) + (n + 1) * (N + 1)
    lo, hi = 2 * N * h, (4 * N - 1) * h; reg = T0 & (A >= lo) & (A < hi); below = T0 & (A < lo); above = T0 & (A >= hi)
    f = lambda S: "%d blocks" % S.sum() + ("" if not S.any() else ", rows %d..%d, J <= %d, max a-J %d" % (A[S].min(), A[S].max(), J[S].max(), (A - J)[S].max()))
    print("n=%d T0 total %d | bound a-J <= %d, J <= %d | transient rows < %d: %s | Theorem-U rows %d..%d: %s | rows >= %d: %s | "
          "H* holds %s | cpu %.1fs maxrss %.0f MB" % (n, T0.sum(), bound, 4 * N, lo, f(below), lo, hi - 1, f(reg), hi, f(above),
          bool((J[T0] <= 4 * N).all() and ((A - J)[T0] <= bound).all()), time.process_time() - t0, B.mem()), flush=True)
