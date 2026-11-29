"""corner235.py MODE NLIST : the corner of the true table X of F1 = ({1,2,n,n+1}, n), cellwise (no int64 block codes, so any n).
Johnny Paglino, 2026-11-28.  Track T235.

X is built exactly as truetab230.truetab (rule from u = 0, reflection at d = 0, exact cone), but the cells of the target box
are kept as a bool array X[a, d] instead of int64 block codes.  Y (T230's reference field, base230.ycode) is rebuilt
cellwise from comb labels: every Y block is a comb C(m) (Fform.comb), a D(m) = C(m) minus {m+4} or T = C(-2) minus {n-3}
(the phicode kinds 1, 2).  `ylab` is a line-by-line copy of lib228.phicode / gamcode / base230.ycode returning (m, kind)
instead of codes; `check` asserts it reproduces base230.ycode for n <= 59.
Modes
  check NLIST : cellwise Y == base230.ycode and cellwise T0 == box230's T0 (n <= 59)
  box NLIST   : H(n) and H*(n) on E_n (box230.boxdims): T0 size by k, extents, max a-J vs a_f(1)+(n+1)(N+1)
  base NLIST  : T234's (CF) on rows a < 2m and (BASE) = (truth = F on {a < 2m, D* <= d < D*+m}), D* = 3p+n; also the max
                lam(a) over rows a < 2m and 2m <= a < (n+1)(n+3)/2 (the gap rows)"""
import sys, os, time, resource
H = os.path.dirname(os.path.abspath(__file__))
for p in ("../t228_round", "../t230_base", "../t32_F1wall"): sys.path.insert(0, os.path.join(H, p))
import numpy as np, Fform
import lib228 as L

def mem(): return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 2**20
def xcells(n, Amax, Dt, fn=None):
    """bool X[a, d] for 0 <= a < Amax, 0 <= d < Dt (exact: truetab230's cone).  With fn: no array is kept; fn(a, d, vals) is
    called once per u-row with the target cells of that row (streaming, memory O(n^2))."""
    S = (1, 2, n, n + 1)
    Umax = 2 * (Amax - 1) + Dt - 1; Smax = 2 * (Amax - 1) + 2 * (Dt - 1)
    Wd = Smax // 2 + n + 3
    X = None if fn else np.zeros((Amax, Dt), bool); rows = {}; dd = np.arange(Wd); nz = dd % n != 0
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
        if u - n - 1 in rows: del rows[u - n - 1]
        d = np.arange(u % 2, min(w, Dt), 2); a = (u - d) // 2
        ok = (a >= 0) & (a < Amax); d = d[ok]; a = a[ok]
        if fn: fn(a, d, row[d])
        else: X[a, d] = row[d]
    return X

def philab(n, af, A, J):
    """lib228.phicode as (label m, kind): kind 0 C(m), 1 D(m) = C(m) - {m+4}, 2 T = C(-2) - {n-3}."""
    N = (n - 1) // 2; h = n + 2
    v = A - J - af + N - 1; q = v // h; s = v % h
    m = np.full(A.shape, -999, np.int64); kind = np.zeros(A.shape, np.int8)
    def put(mask, val, k=0):
        sel = mask & (m == -999); m[sel] = val[sel] if isinstance(val, np.ndarray) else val; kind[sel] = k
    ev = s <= N - 1
    conv = J > N - 1 - s - q
    put(ev & conv & (s >= 1), n - 2 - 2 * s); put(ev & conv & (s == 0), -1); put(ev & ~conv, n - 5 - 2 * s)
    put(s == N, -1)
    put((q <= 0) & (s <= 2 * N), 2 * n - 3 - 2 * s); put((q <= 0) & (s == 2 * N + 1), -3); put(q <= 0, -2)
    put(s == N + 1, -3); put(s == 2 * N + 2, -2)
    put((q >= N) & (s == N + 2), -2); put(q >= N, 2 * n - 2 * s)
    x = N + 1 + q
    put((s == N + 2) & (q == 1), -2, 2); put(s == N + 2, -2)
    put(s < x, 2 * n - 2 * s); put(s == x, 2 * n - 3 - 2 * s, 1); put(s <= 2 * N, 2 * n - 3 - 2 * s); put(s >= 0, -3)
    assert (m >= -3).all() and (m <= n - 4).all()
    return m, kind
def Flab(n, A, J): return Fform.F_label(A, J, n).astype(np.int64), np.zeros(A.shape, np.int8)
def gamlab(n, k, A, J):
    N = (n - 1) // 2; h = n + 2; i = A % h
    afm, af = L.af_rec(n, k - 1), L.af_rec(n, k)
    c1, c2 = L.cut(n, k - 1, A), L.cut(n, k, A)
    l = A - afm - (n + 1) * N
    new = (J <= l) | (l >= c1)
    cs = np.where(i < n, c2, c1)
    mF, kF = Flab(n, A, J); m1, k1 = philab(n, af, A, J); m0, k0 = philab(n, afm, A, J)
    useF = np.where(new, J >= c2, J >= cs)
    m = np.where(useF, mF, np.where(new, m1, m0)); kd = np.where(useF, kF, np.where(new, k1, k0))
    return m, kd
def qk(n, k, A, J): return (A - J - L.af_rec(n, k) + (n - 1) // 2 - 1) // (n + 2)
def kmin(n, A, J):
    K = np.zeros(A.shape, np.int64); k = 1; pend = qk(n, 0, A, J) >= -1
    while pend.any():
        hit = pend & (qk(n, k, A, J) <= -1); K[hit] = k; pend &= ~hit; k += 1
    return K
def ylab(n, A, J):
    K = kmin(n, A, J); m, kd = Flab(n, A, J)
    for k in np.unique(K):
        if k == 0: continue
        sel = K == k; mm, kk = gamlab(n, int(k), A[sel], J[sel]); m[sel] = mm; kd[sel] = kk
    return m, kd, K
def cells_of(n, m, kd):
    """(..., n) bool cells of blocks with labels m, kinds kd."""
    r = np.arange(n)
    c = Fform.comb(m[..., None], r, n)
    c &= ~((kd[..., None] == 1) & (r == m[..., None] + 4))
    c &= ~((kd[..., None] == 2) & (r == n - 3))
    return c
def boxdims(n):
    N = (n - 1) // 2; h = n + 2
    return L.af_rec(n, 1) + (n + 1) * (N + 1) + 5 * N + 3 * h, 5 * N + 5
def grids(A1, J1):
    A = np.arange(A1)[:, None] + 0 * np.arange(J1)[None, :]; return A, 0 * A + np.arange(J1)[None, :]
def t0(n):
    """T0 = {X != Y} on E_n, streaming (Y cells computed per u-row from the block labels)."""
    AB, JB = boxdims(n)
    A, J = grids(AB, JB); m = np.zeros(A.shape, np.int64); kd = np.zeros(A.shape, np.int8); K = np.zeros(A.shape, np.int64)
    for a0 in range(0, AB, 1024):                      # row chunks keep ylab's temporaries small
        sl = slice(a0, a0 + 1024); m[sl], kd[sl], K[sl] = ylab(n, A[sl], J[sl])
    T0 = np.zeros((AB, JB), bool)
    def fn(a, d, v):
        Jd, r = d // n, d % n; mm = m[a, Jd]; kk = kd[a, Jd]
        y = Fform.comb(mm, r, n) & ~((kk == 1) & (r == mm + 4)) & ~((kk == 2) & (r == n - 3))
        bad = y != v
        T0[a[bad], Jd[bad]] = True
    xcells(n, AB, n * JB, fn)
    return T0, A, J, K, m, kd, None

def check(n):
    import base230 as B, box230 as BX
    AB, JB = boxdims(n); A, J = grids(AB, JB)
    m, kd, K = ylab(n, A, J); Yc = cells_of(n, m, kd)
    code = (Yc.astype(np.int64) << np.arange(n)).sum(axis=2)
    same = (code == B.ycode(n, A, J)).all()
    T0, *_ = t0(n)
    import truetab230 as T
    X = T.truetab(n, AB, JB); T0b = X != B.ycode(n, A, J)
    print("n=%d cellwise Y == base230.ycode: %s | cellwise T0 == box230 T0: %s (%d blocks)" % (n, same, (T0 == T0b).all(), T0.sum()),
          flush=True)
def box(n):
    t = time.process_time(); N = (n - 1) // 2; h = n + 2
    T0, A, J, K, m, kd, X = t0(n); AB, JB = boxdims(n)
    aT, JT = int(A[T0].max()), int(J[T0].max()); ajT = int((A - J)[T0].max())
    pred = L.af_rec(n, 1) + (n + 1) * (N + 1)
    byk = {int(k): int((T0 & (K == k)).sum()) for k in np.unique(K[T0])}
    Hn = aT <= AB - h and JT <= JB - 2; Hs = JT <= 4 * N and ajT <= pred
    print("n=%d E_n %dx%d | T0 %d blocks by k %s | a <= %d (A_B-h = %d, %.3f n^2) | J <= %d (4N = %d) | max a-J = %d "
          "(a_f(1)+(n+1)(N+1) = %d) | H(n) %s | H*(n) %s, J-bound %s, (a-J)-bound %s | cpu %.1fs maxrss %.0f MB"
          % (n, AB, JB, T0.sum(), byk, aT, AB - h, aT / n / n, JT, 4 * N, ajT, pred, "HOLDS" if Hn else "FAILS",
             "HOLDS" if Hs else "FAILS", "attained" if JT == 4 * N else "slack", "attained" if ajT == pred else "slack",
             time.process_time() - t, mem()), flush=True)
    return T0, A, J, K, m, kd, X
def base(n):
    t = time.process_time(); N = (n - 1) // 2; h = n + 2; p = n * N; m = n + 1; Ds = 3 * p + n
    Agap = (n + 1) * (n + 3) // 2                      # start of the next ramp (T234)
    Amax = Agap + 2; Dt = 4 * p + 3 * n
    X = xcells(n, Amax, Dt)
    a = np.arange(Amax)[:, None]; d = np.arange(Dt)[None, :]
    Fv = Fform.F(a + 0 * d, d + 0 * a, n).astype(bool)
    diff = X != Fv
    lam = np.array([int(np.nonzero(r)[0][-1]) + 1 if r.any() else 0 for r in diff])
    cf = np.array([n * (x + 1) if x <= n - 1 else (n * (x - 1) if x <= n + 1 else n * (x - N - 2)) for x in range(2 * m)])
    CF = (lam[:2 * m] == cf).all()
    BASE = not diff[:2 * m, Ds:Ds + m].any()
    print("n=%d (CF) rows a < 2m: %s | (BASE) X = F on [0,2m) x [D*, D*+m), D* = 3p+n = %d: %s | max lam a < 2m = %d (3p+n %s) "
          "| max lam on gap rows [2m, (n+1)(n+3)/2 = %d) = %d (<= 3p+n: %s); lam((n+1)(n+3)/2) = %d (4p+n = %d) | cpu %.1fs maxrss %.0f MB"
          % (n, CF, Ds, BASE, lam[:2 * m].max(), lam[:2 * m].max() == Ds, Agap, lam[2 * m:Agap].max(), lam[2 * m:Agap].max() <= Ds,
             lam[Agap], 4 * p + n, time.process_time() - t, mem()), flush=True)
    assert lam.max() < Dt - 2 * n
if __name__ == "__main__":
    mode = sys.argv[1]
    for n in map(int, sys.argv[2].split(",")):
        {"check": check, "box": box, "base": base}[mode](n)
