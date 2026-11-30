"""ref270.py MODE : referee checks of T268 (R2 for F1 = ({1,2,n,n+1}, n), n = 6M+5).  Johnny Paglino, 2026-11-28.  Track T270.
Modes
  arith NLO NHI KHI : exact integer check, every row a of I_K = [A_K, A_{K+1}), K = 2..KHI, n = NLO..NHI (step 6), of the
                      hand steps of T268 section 2: q_{K-1}(J_w) in [0, Lam+3N-1]; q_{K+1}(J_w) <= -1; at J_w the frame of
                      W1 / W2 and its q range; s = (-j-3) mod h in both frames; for J in [cut_K, cut_K + 3N]: q_K <= 0, and
                      q_K = 0 only if i < n; Gamma_{K+1}'s old branch when q_K = 0; the T32 round k of a has K in {k+1, k+2}.
  truex NLIST KMAX  : the TRUE table X (truetab230, built from the rule, not from Y), its row preperiods with wallscan's
                      definition (least tail period), against the bracket n(cut_{K-1}-1) < pre <= n cut_K on every row of
                      I_K, K = 2..KMAX-1; rows that meet {X != Y} are reported separately.  Also pre mod n, and the T264 bound.
"""
import sys, os, time, resource
H = os.path.dirname(os.path.abspath(__file__))
for p in ("../t228_round", "../t230_base"): sys.path.insert(0, os.path.join(H, p))
import numpy as np, lib228 as L

def mem(): return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 2**20
def AK(n, K): return L.af_rec(n, K - 1) + (n - 1) // 2 * K
def q(n, k, a, J): return (a - J - L.af_rec(n, k) + (n - 1) // 2 - 1) // (n + 2)

def arith(nlo, nhi, khi):
    bad = 0; rows = 0
    for n in range(nlo, nhi + 1, 6):
        N = (n - 1) // 2; h = n + 2
        assert L.af_rec(n, 0) == N + 1 - 2 * h
        for K in range(2, khi + 1):
            assert AK(n, K + 1) - AK(n, K) == h * N * (K + 2)          # round length lambda K + mu, lambda = hN, mu = 2hN
            assert L.af_rec(n, K) - L.af_rec(n, K - 1) == h * N * (K + 2) - N
            a = np.arange(AK(n, K), AK(n, K + 1)); i = a % h; hi = (i >= n).astype(np.int64)
            Lam = N * (K - 1) + 1; cutm = Lam + i - 2 * hi; cutk = cutm + N; Jw = cutm - 1
            qm = q(n, K - 1, a, Jw); qK = q(n, K, a, Jw); qp = q(n, K + 1, a, Jw)
            bad += int((qm < 0).sum() + (qm > Lam + 3 * N - 1).sum() + (qp > -1).sum())
            # W2 frame: Lam' = NK+1, q = q_K in [0, Lam'+3N-1]
            w2 = qK >= 0; bad += int((qK[w2] > N * K + 1 + 3 * N - 1).sum())
            # s = (-j-3) mod h in each frame (v_{k-1} = h q + s)
            for kk, LL in ((K, Lam), (K + 1, N * K + 1)):
                v = a - Jw - L.af_rec(n, kk - 1) + N - 1; j = Jw - LL - i
                bad += int((v % h != (-j - 3) % h).sum())
            # upper bound: J >= cut_K (check a 3N-block range; q_k decreases in J)
            for dJ in range(0, 3 * N + 1):
                J = cutk + dJ; qq = q(n, K, a, J)
                bad += int((qq > 0).sum() + ((qq == 0) & (hi == 1)).sum())
                z = qq == 0
                if z.any():                                          # Gamma_{K+1} old branch: line v<hN-1 and row v+j'<hN-1
                    v = (a - J - L.af_rec(n, K) + N - 1)[z]; jp = (J - (N * K + 1) - i)[z]
                    bad += int(((v >= h * N - 1) | (v + jp >= h * N - 1 - 2 * hi[z])).sum())
                    bad += int(((jp < 0)).sum())
                    bad += int(((jp >= N) & (q(n, K + 1, a, J)[z] > -1)).sum())   # j' >= N: needs q_{K+1}<=-1? (not needed: F above)
            rows += len(a)
        # T32 round k -> K in {k+1, k+2}
        for k in range(1, khi):
            a = np.arange(L.rk(n, k), L.rk(n, k + 1))
            Ks = np.searchsorted(np.array([AK(n, K) for K in range(1, khi + 3)]), a, side="right")  # index -> K
            bad += int(((Ks != k + 1) & (Ks != k + 2)).sum())
    print("ARITH n=%d..%d K=2..%d: %d rows, %d failures | cpu %.1fs" % (nlo, nhi, khi, rows, bad, time.process_time()))
    return bad == 0

def pre_rows(bits, n):
    N = (n - 1) // 2; p = n * N; D = bits.shape[1]; tail = bits[:, D - 3 * p:]
    assert (tail[:, p:] == tail[:, :-p]).all(), "tail not p-periodic"
    per = np.full(bits.shape[0], p)
    for c in sorted(x for x in range(1, p) if p % x == 0):
        ok = (tail[:, c:] == tail[:, :-c]).all(1) & (per == p); per[ok] = c
    pre = np.zeros(bits.shape[0], np.int64)
    for P in np.unique(per):
        sel = np.where(per == P)[0]; diff = bits[sel, :D - P] != bits[sel, P:]
        pre[sel] = np.where(diff.any(1), D - P - np.argmax(diff[:, ::-1], 1), 0)
    return pre, per

def truex(ns, KMAX):
    import truetab230 as T, base230 as B, box230 as BX
    for n in ns:
        t0 = time.process_time(); N = (n - 1) // 2; h = n + 2; p = n * N
        Jmax = N * KMAX + h + 3 * n + 4 * N; Amax = AK(n, KMAX) + 2
        X = T.truetab(n, Amax, Jmax)
        A = np.arange(Amax)[:, None] + 0 * np.arange(Jmax)[None, :]; Jg = 0 * A + np.arange(Jmax)[None, :]
        Y = B.ycode(n, A, Jg); badrow = (X != Y).any(1)
        AB, JB = BX.boxdims(n)
        bits = ((X[:, :, None] >> np.arange(n)[None, None, :]) & 1).astype(np.int8).reshape(Amax, Jmax * n)
        pre, per = pre_rows(bits, n)
        out = dict(viol=0, violT0=0, rows=0, nmod=0, t264=0)
        lo264 = hi_ = -10**9; lo_ = 10**9
        for K in range(2, KMAX):
            a = np.arange(AK(n, K), AK(n, K + 1)); i = a % h; hi = (i >= n).astype(np.int64)
            cutm = N * (K - 1) + 1 + i - 2 * hi; cutk = cutm + N; pr = pre[a]
            v = (pr <= n * (cutm - 1)) | (pr > n * cutk)
            out["viol"] += int((v & ~badrow[a]).sum()); out["violT0"] += int((v & badrow[a]).sum()); out["rows"] += len(a)
            g = ~badrow[a]
            out["nmod"] += int((pr[g] % n != 0).sum())
            out["t264"] += int((pr[g] > p * K + n * (h + 1)).sum())
            d = pr[g] - p * K
            if len(d): lo_ = min(lo_, int(d.min())); hi_ = max(hi_, int(d.max()))
        Mx = np.maximum.accumulate(pre); t32 = []
        for k in range(1, 40):
            a0, a1 = L.rk(n, k), L.rk(n, k + 1)
            if a1 > AK(n, KMAX) or a0 < 0: continue
            if badrow[a0:a1].any(): continue
            t32.append((k, int((pre[a0:a1] - p * k).min()), int((pre[a0:a1] - p * k).max()), int((Mx[a0:a1] - p * k).min()), int((Mx[a0:a1] - p * k).max())))
        print("T32 n=%d (complete rounds clear of X!=Y rows; p=%d, 3p+n=%d, 2p+2n=%d, 2p+6n=%d, p+n=%d): (k, min pre-pk, max pre-pk, min M-pk, max M-pk) %s"
              % (n, p, 3 * p + n, 2 * p + 2 * n, 2 * p + 6 * n, p + n, t32))
        print("TRUEX n=%d K=2..%d (rows %d): bracket violations off {X!=Y} rows %d, on them %d | rows meeting X!=Y: %d, last %s "
              "(A_B = %d) | least tail periods %s | pre mod n != 0 on %d rows | pre - pK in [%d, %d] (bracket allows (-p, 2p+n] = (%d, %d]); "
              "T264 bound pK+n(h+1) = pK+%d exceeded on %d rows | cpu %.1fs maxrss %.0f MB"
              % (n, KMAX - 1, out["rows"], out["viol"], out["violT0"], int(badrow.sum()), int(np.where(badrow)[0].max()) if badrow.any() else "-",
                 AB, sorted(set(per[AK(n, 2):AK(n, KMAX)].tolist())), out["nmod"], lo_, hi_, -p, 2 * p + n, n * (h + 1), out["t264"],
                 time.process_time() - t0, mem()), flush=True)

if __name__ == "__main__":
    m = sys.argv[1]
    if m == "arith": sys.exit(0 if arith(int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])) else 1)
    elif m == "truex": truex([int(x) for x in sys.argv[2].split(",")], int(sys.argv[3]))
