"""box230.py MODE NLIST : the per-n remainder H(n) of T230 and the closed-form side conditions.  Johnny Paglino, 2026-11-28.
Y (base230.ycode): F where q_0 <= -2 (J >= a + 3h - 1); Gamma_k with k = min{k >= 1: q_k <= -1} elsewhere.
Box E_n = {0 <= a < A_B, 0 <= J < J_B},  J_B = 5N + 5,  A_B = a_f(1) + (n+1)(N+1) + 5N + 3h.
H(n):  T0 := {(a, J) in E_n : X != Y}  lies in the inner box {a <= A_B - h, J <= J_B - 2}  (no read of a block outside E_n
       reaches T0: reads move a by -(n+1)..0 and J by -1..+1).
Modes
  box NLIST      : build X on E_n (truetab230, exact cone), report T0 (size, extents, max a - J vs a_f(1) + (n+1)(N+1)), H(n).
  outside NLIST K: [computed] X = Y on every block of the larger region of truetab230.run(n, K) outside E_n (direct check of
                   the conclusion), and the class of each outside block (C0 F side, C1/C2 k <= 2 with J >= J_B, C2' k = 2 with
                   a >= A_B, C3 k >= 3); asserts no outside block has k = 1 with J < J_B or q_0 <= -2 with J < J_B.
  glue NLIST K   : [computed] closed forms: Gamma_k = Gamma_{k+1} on Dom_k and Dom_{k+1} overlap {q_k in [-2, 0]}, k = 2..K,
                   for blocks 0 <= J < N(K+2) + 3n (the overlap reduction T228 left [argued])."""
import sys, os, time, resource
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H); sys.path.insert(0, os.path.join(H, "../t228_round"))
import numpy as np, lib228 as L, truetab230 as T, base230 as B

def boxdims(n):
    N = (n - 1) // 2; h = n + 2
    JB = 5 * N + 5; AB = L.af_rec(n, 1) + (n + 1) * (N + 1) + 5 * N + 3 * h
    return AB, JB
def grids(A0, A1, J1):
    A = np.arange(A0, A1)[:, None] + 0 * np.arange(J1)[None, :]; return A, 0 * A + np.arange(J1)[None, :]
def mem(): return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 2**20
def box(n):
    t0 = time.process_time(); N = (n - 1) // 2; h = n + 2
    AB, JB = boxdims(n)
    X = T.truetab(n, AB, JB); A, J = grids(0, AB, JB)
    Y = B.ycode(n, A, J); T0 = X != Y
    aT, JT = int(A[T0].max()), int(J[T0].max()); ajT = int((A - J)[T0].max())
    pred = L.af_rec(n, 1) + (n + 1) * (N + 1)
    K = B.kmin(n, A, J)
    byk = {int(k): int((T0 & (K == k)).sum()) for k in np.unique(K)}
    ok = aT <= AB - h and JT <= JB - 2
    print("n=%d E_n %dx%d | T0 %d blocks by k %s | a <= %d (A_B-h = %d, %.3f n^2), J <= %d (4N = %d, J_B-2 = %d), max a-J = %d "
          "(a_f(1)+(n+1)(N+1) = %d) | H(n) %s | cpu %.1fs maxrss %.0f MB" % (n, AB, JB, T0.sum(), byk, aT, AB - h, aT / n / n, JT,
          4 * N, JB - 2, ajT, pred, "HOLDS" if ok else "FAILS", time.process_time() - t0, mem()), flush=True)
    return ok
def outside(n, KMAX):
    t0 = time.process_time(); N = (n - 1) // 2; h = n + 2; AB, JB = boxdims(n)
    Jmax = N * KMAX + h + 3 * n; Amax = L.af_rec(n, KMAX) + Jmax + 2 * h
    X = T.truetab(n, Amax, Jmax); A, J = grids(0, Amax, Jmax)
    out = (A >= AB) | (J >= JB)
    # only blocks whose u + d stays inside truetab's exact cone and whose k <= KMAX (Y defined by Gamma_k, k <= KMAX)
    K = B.kmin(n, A, J); sel = out & (K <= KMAX)
    Y = np.zeros(A.shape, np.int64); Y[sel] = B.ycode(n, A[sel], J[sel])
    bad = int((sel & (X != Y)).sum())
    q0 = B.qk(n, 0, A, J)
    C0 = sel & (q0 <= -2); C12 = sel & ~C0 & (K <= 2) & (J >= JB); C2p = sel & (K == 2) & (J < JB); C3 = sel & (K >= 3)
    bad1 = int((sel & (K == 1) & (J < JB)).sum()) + int((C0 & (J < JB)).sum()) + int((C2p & (A < AB)).sum())
    print("n=%d outside E_n (region %dx%d, k <= %d): %d blocks, X != Y %d | classes C0 %d C1/C2 %d C2' %d C3 %d, unclassified %d, "
          "forbidden %d | cpu %.1fs maxrss %.0f MB" % (n, Amax, Jmax, KMAX, sel.sum(), bad, C0.sum(), C12.sum(), C2p.sum(), C3.sum(),
          int(sel.sum() - C0.sum() - C12.sum() - C2p.sum() - C3.sum()), bad1, time.process_time() - t0, mem()), flush=True)
def glue(n, KMAX):
    N = (n - 1) // 2; h = n + 2; tot = bad = 0
    for k in range(2, KMAX + 1):
        Jm = N * (k + 2) + 3 * n
        lo = L.af_rec(n, k) - 2 * h - N; hi = L.af_rec(n, k) + Jm + h
        A, J = grids(max(lo, 0), hi, Jm)
        qq = B.qk(n, k, A, J); ov = (qq >= -2) & (qq <= 0)
        g1 = L.gamcode(n, k, A, J); g2 = L.gamcode(n, k + 1, A, J)
        tot += int(ov.sum()); bad += int((ov & (g1 != g2)).sum())
    print("n=%d glue Gamma_k = Gamma_{k+1} on {q_k in [-2,0]}, k = 2..%d: %d blocks, %d differ" % (n, KMAX, tot, bad), flush=True)
if __name__ == "__main__":
    mode = sys.argv[1]; ns = list(map(int, sys.argv[2].split(",")))
    for n in ns:
        if mode == "box": box(n)
        elif mode == "outside": outside(n, int(sys.argv[3]))
        elif mode == "glue": glue(n, int(sys.argv[3]))
    if mode == "window":                       # base230.window with T0's real bounding box (from box)
        for n in ns:
            X = T.truetab(n, *boxdims(n)); A, J = grids(0, *boxdims(n)); T0 = X != B.ycode(n, A, J)
            print("n=%d T0 bounding box a <= %d, J <= %d" % (n, A[T0].max(), J[T0].max()), flush=True)
            print("  pieces equal F and off T0:", B.window(n, int(A[T0].max()), int(J[T0].max())), flush=True)
