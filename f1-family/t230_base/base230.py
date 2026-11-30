"""base230.py MODE NLIST : the per-n part of T230's base theorem.  Johnny Paglino, 2026-11-28.  Track T230.
Y (closed form, ycode): on the quadrant a >= 0, J >= 0 (block (a, J), d in [nJ, nJ+n)),
  Y = F                      if q_0 <= -2                          (q_k = floor((a - J - a_f(k) + N - 1)/h), a_f = lib228.af_rec)
  Y = Gamma_k, k = min{k >= 1 : q_k <= -1}   otherwise             (then q_{k-1} >= -1: the block is in Core_k)
T0 := {blocks of the box where the true table X != Y}.
Modes
  box NLIST    : SUPERSEDED by box230.py box (smaller box, correct margins; this mode's M2 test is wrong: it asks 3n+2h < J_B). Was: build X exactly on the box  0 <= a < A_B = ceil(2.5 n^2) + 4h,  0 <= J < J_B = 3N + 2h + 8  (truetab230.truetab),
                 print T0's size and bounding box, and check the MARGIN conditions:
                   (M1) T0 within {a <= A_B - h - 1, J <= J_B - 4}  (no block outside the box reads a T0 block: reads move a by
                        at most n+1 and J by at most 2);
                   (M2) the special set E lies in the box: Core_1 blocks with J = 0 (a <= a_f(1) + 2h) and blocks with
                        a <= n+1, J <= 3n + 2h (band cells near the diagonal).
  window NLIST : closed forms only (no table): Y = F on (i) the held columns of the cert window (d in [W-m, W), u in (u*, Ue]),
                 (ii) the slab's F part (u in (u*-m, u*], a < a1-m, d < W), (iii) zgen's fit box (a in [1000, 1000+h),
                 d in [dref, dref+p)); and these pieces avoid the rows of T0 (a <= aT, from box) -- passed as aT=ceil(2.5n^2).
  cross NLIST  : [computed] the cert window itself (lib228.getwin, zgen unchanged) against Y on every block inside the window.
                 Memory grows with n: n <= 35 only (n = 35 about 1 GB)."""
import sys, os, time, resource
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H); sys.path.insert(0, os.path.join(H, "../t228_round"))
import numpy as np, lib228 as L, truetab230 as T

def qk(n, k, A, J): return (A - J - L.af_rec(n, k) + (n - 1) // 2 - 1) // (n + 2)
def kmin(n, A, J):
    """k = min{k >= 1: q_k <= -1} (0 where q_0 <= -2)."""
    K = np.zeros(A.shape, np.int64); k = 1
    pend = qk(n, 0, A, J) >= -1
    while pend.any():
        hit = pend & (qk(n, k, A, J) <= -1); K[hit] = k; pend &= ~hit; k += 1
        assert k < 10000
    return K
def ycode(n, A, J):
    K = kmin(n, A, J); out = L.Fcode(n, A, J)
    for k in np.unique(K):
        if k == 0: continue
        sel = K == k; out[sel] = L.gamcode(n, int(k), A[sel], J[sel])
    return out
def mem(): return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 2**20
def boxsize(n):
    N = (n - 1) // 2; h = n + 2
    return -(-5 * n * n // 2) + 4 * h, 3 * N + 2 * h + 8
def box(n):
    t0 = time.process_time(); N = (n - 1) // 2; h = n + 2
    AB, JB = boxsize(n)
    X = T.truetab(n, AB, JB)
    A = np.arange(AB)[:, None] + 0 * np.arange(JB)[None, :]; Jg = 0 * A + np.arange(JB)[None, :]
    Y = ycode(n, A, Jg); T0 = X != Y
    aT, JT = int(A[T0].max()), int(Jg[T0].max())
    M1 = aT <= AB - h - 1 and JT <= JB - 4
    M2 = L.af_rec(n, 1) + 2 * h < AB and n + 1 < AB and 3 * n + 2 * h < JB
    q0 = qk(n, 0, A, Jg)
    print("n=%d box %dx%d | T0: %d blocks, rows a <= %d (%.3f n^2), J <= %d (3N+h = %d), a-J in [%d, %d], q_0 >= %d | M1 %s M2 %s | "
          "X=Y on %d box blocks | cpu %.1fs maxrss %.0f MB" % (n, AB, JB, T0.sum(), aT, aT / n / n, JT, 3 * N + h,
          (A - Jg)[T0].min(), (A - Jg)[T0].max(), q0[T0].min(), M1, M2, (~T0).sum(), time.process_time() - t0, mem()), flush=True)
    return M1 and M2, aT
def blocks_of_cells(n, us, ds):
    a = (us - ds) // 2; return a, ds // n
def window(n, aT=None, JT=None):
    N = (n - 1) // 2; h = n + 2; p = n * N; m = n + 1
    D = L.c39.params(n, L.k0def(n), **L.certov(n)); W, us, Ue, dref = D["W"], D["ustar"], D["Ue"], D["dref"]
    if aT is None: aT = -(-5 * n * n // 2)
    if JT is None: JT = 3 * N + 2 * h + 8
    off = lambda A, J: bool(((A > aT) | (J > JT)).all())   # every block outside T0's bounding box
    res = {}
    # (i) held columns: blocks J in [(W-m)//n, (W-1)//n], rows a with 2a + d in (u*, Ue]
    Js = np.arange((W - m) // n, (W - 1) // n + 1)
    a_lo = (us + 1 - n * (Js.max() + 1)) // 2 - 1; a_hi = (Ue - n * Js.min()) // 2 + 1
    A = np.arange(max(a_lo, 0), a_hi + 1)[:, None] + 0 * Js[None, :]; J = 0 * A + Js[None, :]
    res["held"] = (int(A.size), int((ycode(n, A, J) != L.Fcode(n, A, J)).sum()), off(A, J))
    # (ii) slab F part: rows u in (u*-m, u*], a < a1 - m, d < W
    a1 = D["a1"]; d = np.arange(W); bl = set()
    for u in range(us - m + 1, us + 1):
        a = (u - d) // 2; sel = ((u - d) % 2 == 0) & (a < a1 - m) & (a >= 0)
        bl.update(zip(a[sel].tolist(), (d[sel] // n).tolist()))
    bl = np.array(sorted(bl)) if bl else np.zeros((0, 2), np.int64)
    if len(bl):
        A, J = bl[:, :1], bl[:, 1:]
        res["slab"] = (len(bl), int((ycode(n, A, J) != L.Fcode(n, A, J)).sum()), off(A, J))
    else: res["slab"] = (0, 0, True)
    # (iii) zgen fit box a in [1000, 1000+h), d in [dref, dref + p)
    A = np.arange(1000, 1000 + h)[:, None] + 0 * np.arange(dref // n, (dref + p) // n + 1)[None, :]
    J = 0 * A + np.arange(dref // n, (dref + p) // n + 1)[None, :]
    res["fit"] = (int(A.size), int((ycode(n, A, J) != L.Fcode(n, A, J)).sum()), off(A, J))
    # T0 below the window: rows of T0 < first window row's a near the wall (u* - m)/2
    res["T0_below_slab"] = 2 * aT + 0 < us - m
    print("n=%d window closed forms: held columns %d blocks, Y != F %d, beyond T0 %s | slab F part %d blocks, Y != F %d, off T0 %s | "
          "fit box %d blocks, Y != F %d, off T0 %s | T0 rows below u*-m: %s" % ((n,) + res["held"] + res["slab"] + res["fit"] + (res["T0_below_slab"],)), flush=True)
    return all(r[1] == 0 and r[2] for k, r in res.items() if k != "T0_below_slab") and res["T0_below_slab"]
DIF = []; CODEAT = {}
def cross(n):
    t0 = time.process_time(); N = (n - 1) // 2; h = n + 2; k0 = L.k0def(n)
    D = L.c39.params(n, k0, **L.certov(n))
    D, Z, Uk = L.getwin(n, k0, D["ustar"] + 1, strict=False); W = D["W"]; JM = W // n; Ue = D["Ue"]
    a_lo = max(0, (Uk - n * JM) // 2 - 1); a_hi = Ue // 2 + 1
    Lab, Code = L.labfield(Z, Uk, n, a_lo, a_hi, JM); del Z
    import box230 as BX
    AB, JB = BX.boxdims(n); XE = T.truetab(n, AB, JB); jj = min(JB, JM)
    if a_lo < AB:
        sub_w = (Lab[:AB - a_lo, :jj] != -98); sub_c = Code[:AB - a_lo, :jj]; sub_x = XE[a_lo:AB, :jj]
        print("  window blocks inside the box E_n: %d, window != X at %d" % (int(sub_w.sum()), int((sub_w & (sub_c != sub_x)).sum())), flush=True)
    else: print("  window starts above the box E_n (a_lo %d >= A_B %d)" % (a_lo, AB), flush=True)
    inw = Lab != -98
    nb = 0; bad = 0; DIF.clear()
    for a0 in range(a_lo, a_hi, 2000):                      # chunked to bound memory
        a1 = min(a0 + 2000, a_hi)
        A = np.arange(a0, a1)[:, None] + 0 * np.arange(JM)[None, :]; J = 0 * A + np.arange(JM)[None, :]
        sel = inw[a0 - a_lo:a1 - a_lo]
        Y = ycode(n, A, J); nb += int(sel.sum()); bad += int((sel & (Code[a0 - a_lo:a1 - a_lo] != Y)).sum())
        dif = sel & (Code[a0 - a_lo:a1 - a_lo] != Y)
        DIF.extend(zip(A[dif].tolist(), J[dif].tolist()))
        CODEAT.update(zip(zip(A[dif].tolist(), J[dif].tolist()), Code[a0 - a_lo:a1 - a_lo][dif].tolist()))
    print("n=%d cert window (zgen, dref %d, check-strip violations %d) vs Y on all %d window blocks: %d differ | cpu %.1fs maxrss %.0f MB"
          % (n, D["dref"], L.VIOL[n], nb, bad, time.process_time() - t0, mem()), flush=True)
    if DIF:
        Ad = np.array(DIF); us_ = 2 * Ad[:, 0] + n * Ad[:, 1]
        print("  differing blocks (a, J): a in [%d, %d], J in [%d, %d], u = 2a + nJ in [%d, %d]; window rows u in [%d, %d]; first: %s"
              % (Ad[:, 0].min(), Ad[:, 0].max(), Ad[:, 1].min(), Ad[:, 1].max(), us_.min(), us_.max(), Uk, Ue, DIF[:6]), flush=True)
        XA = T.truetab(n, int(Ad[:, 0].max()) + 1, int(Ad[:, 1].max()) + 1)
        Cd = np.array([CODEAT[t] for t in DIF]); Xd = XA[Ad[:, 0], Ad[:, 1]]
        Yd = ycode(n, Ad[:, :1], Ad[:, 1:])[:, 0]
        print("  at these blocks: window = true table X at %d of %d; X != Y at %d of %d (i.e. they lie in T0)"
              % (int((Cd == Xd).sum()), len(DIF), int((Xd != Yd).sum()), len(DIF)), flush=True)
if __name__ == "__main__":
    mode = sys.argv[1]
    for n in map(int, sys.argv[2].split(",")):
        if mode == "box": box(n)
        elif mode == "window": window(n)
        elif mode == "cross": cross(n)
