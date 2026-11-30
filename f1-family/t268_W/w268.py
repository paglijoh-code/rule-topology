"""w268.py MODE : family (W) of T264/T268 -- the witness block below the seam -- for F1 = ({1,2,n,n+1}, n), all n = 6M+5, M >= 1.
Author: Johnny Paglino, 2026-11-28.  Track T268.  Engine: m11/t44_F1table/lp44.py (exact, Farkas-certified case prover); the
round field Gamma and the F evaluator are T228's round228.gam / round228.Ffield, imported unchanged.

Coordinates (T228).  N = (n-1)/2, h = n+2, block (a, J), i = a mod h.  Round K: Lam = N(K-1)+1, seam coordinate j = J - Lam - i,
Phi_{K-1} coordinates v = a - J - a_f(K-1) + N - 1 = h q + s, s = (-j-3) mod h (T228 fact 1).  cut_K(a) = Lam + N + i - 2[i>=n],
cut_{K-1}(a) = Lam + i - 2[i>=n].  The witness block J_w(a) = cut_{K-1}(a) - 1 has j = -1 - 2[i >= n].

STATEMENT (W).  For every M >= 1, every Lam >= (K1-1)N + 1 (round K >= K1), every residue i in [0, h) and every q in [0, Lam+3N-1]:
  (W1) at j = -1 - 2[i>=n] (round K's coordinates)            Gamma_K's block code differs from F's block code;
  (W2) at j = -1 - 2[i>=n] - N (round K+1's coordinates, Lam = lambda_K)  the same, for Gamma_{K+1}.
  The difference is exhibited at one residue r from the list R* = {1, 2, 3, 4, m_F+1, m_F+2, m_F+3, m_F+4} (m_F = F's comb label),
  0 < r < n.  (W1 is used for blocks with q_K <= -1, W2 for q_K >= 0; see RESULT.md section 2.)
Modes
  all        : prove W1 and W2 (lo: i in [0,n-1]; hi: i in {n, n+1}); 4 families x 3 residue cases of i (i = 3I + iota).
  sanity NL  : the evaluator against lib228.gamcode / Fcode at the concrete witness blocks of every row of rounds K = 3..8, and
               the row preperiod bracket n(cut_{K-1}-1) < pre <= n cut_K against pre268 (Y) on the same rows.
  period     : LEMMA P -- in every F row, the 6-cell gap after a 1 (a 1 at d, zeros at d+1..d+6) occurs exactly at
               (comb label, residue) = (n-4, n-4) for i < n and (-2, n-3) for i >= n, i.e. once per period p; so F's least
               period is p, and wallscan's pre (least period) equals pre_p.  Plus sanity vs Fform (n = 11..89) and 2 mutants.
  mutate     : false variants must be rejected (witness moved, candidate list cut, Lemma S widened, wrong q range for W2)."""
import sys, os, time
HD = os.path.dirname(os.path.abspath(__file__))
for p in ("../t228_round", "../t44_F1table", "../t223_lattice", "../t230_base", "../t32_F1wall"): sys.path.insert(0, os.path.join(HD, p))
sys.path.insert(0, HD)
import round228 as R, lp44
from lp44 import add, sub, mul, addc
L, n_, N_, h_, LAM, normmod = R.L, R.n_, R.N_, R.h_, R.LAM, R.normmod
K1 = [2]
MUT = set()

def jw_form(hi, off):
    j = L(-3) if hi else L(-1)
    if "jw0" in MUT: j = addc(j, 1)                    # witness at J = cut_{K-1}: false on the rows with S = cut_{K-1}
    if "jwK" in MUT: j = addc(add(j, N_), 0)          # witness at J = cut_K - 1: false on the rows with S = cut_{K-1}
    return sub(j, N_) if off else j
def mF_form(o, i, j):
    if o.ge(sub(sub(n_, i), L(1))):
        jj, _ = normmod(o, j, N_); return addc(mul(jj, 2), -1)
    jj, _ = normmod(o, addc(j, 2), N_); return addc(mul(jj, 2), -2)
def cands(o, i, j):
    m = mF_form(o, i, j)
    if "cand" in MUT: return [L(1), L(2), L(3), L(4)]           # labels dropped: false where the first difference is at m_F+3
    return [L(1), L(2), L(3), L(4)] + [addc(m, c) for c in (1, 2, 3, 4)]
def wprop(hi, off, iota):
    i = L(iota, I=3); q = L(q=1); j = jw_form(hi, off); J = add(add(LAM, i), j)
    def prop(o):
        s, _ = normmod(o, sub(L(-3), j), h_)
        for r in cands(o, i, j):
            if not (o.ge(addc(r, -1)) and o.ge(sub(addc(n_, -1), r))): continue
            g = R.Ffield(o, i, j, r) if "gamF" in MUT else R.gam(o, q, s, J, i, j, r)
            if g != R.Ffield(o, i, j, r): return True
        return False
    return prop
def wcons(hi, off, iota):
    i = L(iota, I=3); q = L(q=1)
    c = [L(-1, M=1), sub(LAM, addc(mul(N_, K1[0] - 1), 1)), q, sub(add(LAM, addc(mul(N_, 3), -1)), q)]
    if hi: c += [sub(i, n_), sub(addc(n_, 1), i)]
    else: c += [i, sub(addc(n_, -1), i)]
    return c
def run(quiet=False, stop_first=False, budget=0):
    ok = True; leaves = certs = 0; tot = 0.0; bad = []
    for off in (0, 1):
        for hi in (0, 1):
            for iota in range(3):
                b = time.process_time() + budget if budget else 0
                try: res, fails, dt = lp44.prove(wprop(hi, off, iota), wcons(hi, off, iota), R.NV, b)
                except TimeoutError: res, fails, dt = "TIMEOUT", [], budget
                tot += dt; leaves += lp44.STAT["leaves"]; certs += lp44.STAT["cert"]; ok &= res in ("OK", "empty")
                if not quiet:
                    print("W%d %s iota=%d: %s leaves %d LPs %d certs %d %.2fs" % (1 + off, "hi" if hi else "lo", iota, res,
                          lp44.STAT["leaves"], lp44.STAT["lp"], lp44.STAT["cert"], dt), flush=True)
                    for c_, wit in fails[:2]: print("   failing witness (M,R,I,V,q,Lam) =", tuple(str(v) for v in wit))
                if res not in ("OK", "empty"):
                    bad.append(("W%d" % (1 + off), "hi" if hi else "lo", iota, res))
                    if stop_first: return ok, leaves, certs, tot, bad
    return ok, leaves, certs, tot, bad

def sanity(ns, Ks=range(3, 9)):
    import numpy as np, lib228, base230, pre268
    from lp44 import Conc
    t0 = time.process_time(); allok = True
    for n in ns:
        M = (n - 5) // 6; N = (n - 1) // 2; h = n + 2
        ev = evbad = rows = brk = kq = 0
        for K in Ks:
            Lam = N * (K - 1) + 1; afm = lib228.af_rec(n, K - 1)
            a = np.arange(afm + N * K, lib228.af_rec(n, K) + N * (K + 1)); i = a % h
            cutm = Lam + i - 2 * (i >= n); cutk = cutm + N; Jw = cutm - 1
            pre, _ = pre268.pres(n, int(a[0]), int(a[-1]) + 1)
            brk += int(((pre <= n * (cutm - 1)) | (pre > n * cutk)).sum()); rows += len(a)
            km = base230.kmin(n, a, Jw); kq += int(((km != K) & (km != K + 1)).sum())
            Y = base230.ycode(n, a, Jw)
            for t in range(len(a)):
                k_ = int(km[t]); off = k_ - K; Lk = Lam + N * off
                ii = int(i[t]); hi = ii >= n; jj = -1 - 2 * hi - N * off
                v = int(a[t]) - int(Jw[t]) - lib228.af_rec(n, k_ - 1) + N - 1; q = v // h
                assert v % h == (-jj - 3) % h
                o = Conc((M, 0, ii // 3, 0, q, Lk))
                iv = L(ii % 3, I=3); qv = L(q=1); jv = sub(jw_form(hi, off), L(0)) if True else None
                Jv = add(add(LAM, iv), jv); sv, _ = normmod(o, sub(L(-3), jv), h_)
                for r in range(n):
                    e = R.gam(o, qv, sv, Jv, iv, jv, L(r)); ev += 1
                    if e != bool(int(Y[t]) >> r & 1): evbad += 1
                assert 0 <= q <= Lk + 3 * N - 1, (n, K, q)
                assert wprop(hi, off, ii % 3)(o), ("W false at a concrete point", n, K, int(a[t]))
        allok &= evbad == 0 and brk == 0 and kq == 0
        print("n=%d rounds K=%d..%d: %d rows; kmin at J_w in {K, K+1}: %s; evaluator vs ycode at J_w: %d of %d differ; "
              "pre outside (n(cut_{K-1}-1), n cut_K]: %d rows" % (n, Ks[0], Ks[-1], rows, kq == 0, evbad, ev, brk), flush=True)
    print("SANITY %s | cpu %.1fs" % ("OK" if allok else "FAIL", time.process_time() - t0))

# ---------- LEMMA P: an F row has least period exactly p (needed because wallscan.c measures pre with the LEAST tail period)
def one(o, i, w, r, t):
    r2, k = normmod(o, addc(r, t), n_)                 # d + t: residue r2, block j' = w - k (k in {0, -1})
    return R.Ffield(o, i, sub(w, L(k)), r2)
def pprop(o_i, o_w, o_r):
    i = L(o_i, I=3); w = L(o_w, V=3); r = L(o_r, R=3)
    def prop(o):
        gap = one(o, i, w, r, 0) and not any(one(o, i, w, r, t) for t in range(1, 7))
        hi = o.ge(sub(i, n_))
        ms = L(-2) if hi else addc(n_, -4)
        rs = addc(n_, -3) if hi else addc(n_, -4)
        if "pr" in MUT: rs = addc(rs, -1)
        if "pm" in MUT: ms = addc(ms, -2)
        m = mF_form(o, i, w)
        star = R.eq(o, m, ms) and R.eq(o, r, rs)
        return gap == star
    return prop
def pcons(o_i, o_w, o_r):
    i = L(o_i, I=3); w = L(o_w, V=3); r = L(o_r, R=3)
    return [L(-1, M=1), i, sub(addc(h_, -1), i), w, sub(addc(N_, -1), w), r, sub(addc(n_, -1), r)]
def run_period(quiet=False, stop_first=False, budget=0):
    ok = True; leaves = certs = 0; tot = 0.0; bad = []
    for cs in [(x, y, z) for x in range(3) for y in range(3) for z in range(3)]:
        b = time.process_time() + budget if budget else 0
        try: res, fails, dt = lp44.prove(pprop(*cs), pcons(*cs), R.NV, b)
        except TimeoutError: res, fails, dt = "TIMEOUT", [], budget
        tot += dt; leaves += lp44.STAT["leaves"]; certs += lp44.STAT["cert"]; ok &= res in ("OK", "empty")
        if not quiet: print("P case %s %s leaves %d certs %d %.2fs" % (cs, res, lp44.STAT["leaves"], lp44.STAT["cert"], dt), flush=True)
        if res not in ("OK", "empty"):
            bad.append((cs, res))
            if stop_first: break
    return ok, leaves, certs, tot, bad
def period_sanity(ns):
    import numpy as np, Fform
    from lp44 import Conc
    bad = cnt = 0
    for n in ns:
        M = (n - 5) // 6; N = (n - 1) // 2; h = n + 2; p = n * N
        for i in range(h):
            a = 5 * h + i; d = np.arange(5 * p, 7 * p + 8); x = Fform.F(np.full(d.shape, a), d, n)
            for w in range(N):
                lab = 2 * w - 1 if i < n else 2 * ((w + 2) % N) - 2
                J = next(J for J in range(5 * N, 6 * N) if int(Fform.F_label(np.array(a), np.array(J), n)) == lab)
                for r in range(n):
                    o = Conc((M, r // 3, i // 3, w // 3, 0, 0)); cnt += 1
                    k = n * J + r - 5 * p
                    gap = bool(x[k]) and not x[k + 1:k + 7].any()
                    ev = one(o, L(i % 3, I=3), L(w % 3, V=3), L(r % 3, R=3), 0)
                    if ev != bool(x[k]) or not pprop(i % 3, w % 3, r % 3)(o): bad += 1
                    star = (lab == (-2 if i >= n else n - 4)) and r == (n - 3 if i >= n else n - 4)
                    if gap != star: bad += 1
    print("LEMMA P sanity n=%s: %d evaluations, %d disagreements with Fform" % (",".join(map(str, ns)), cnt, bad))
    return bad == 0

MUTANTS = ("jw0", "jwK", "cand", "gamF")
if __name__ == "__main__":
    args = [x for x in sys.argv[1:] if not x.startswith("--")]
    for x in sys.argv[1:]:
        if x.startswith("--k1="): K1[0] = int(x[5:])
    mode = args[0]
    if mode == "all":
        ok, leaves, certs, tot, bad = run()
        print("THEOREM W (K1=%d): %s" % (K1[0], "ALL OK" if ok else "SOME FAIL %s" % bad), "| leaves", leaves, "certificates", certs, "| %.1fs" % tot)
        R.K1[0] = K1[0]; ok2, l2, c2, t2, b2 = R.run("slack", quiet=True)
        print("LEMMA S (T228, rerun at Lam >= %dN+1, i.e. every round k >= %d): %s | leaves %d certificates %d | %.1fs" % (K1[0], K1[0], "ALL OK" if ok2 else "FAIL %s" % b2, l2, c2, t2))
    elif mode == "period":
        ok, leaves, certs, tot, bad = run_period(quiet=True)
        print("LEMMA P: %s | 27 cases, leaves %d certificates %d | %.1fs" % ("ALL OK" if ok else "SOME FAIL %s" % bad, leaves, certs, tot))
        period_sanity(list(range(11, 90, 6)))
        for mu in ("pr", "pm"):
            MUT.clear(); MUT.add(mu); ok, *_ , bad = run_period(quiet=True, stop_first=True, budget=60); MUT.clear()
            print("mutation %-3s -> %s" % (mu, "ACCEPTED" if ok else "rejected %s" % (bad[0],)))
    elif mode == "sanity":
        sanity([int(x) for x in args[1].split(",")])
    elif mode == "mutate":
        for mu in (args[1].split(",") if len(args) > 1 else MUTANTS + ("slackneg",)):
            MUT.clear(); MUT.add(mu)
            if mu == "slackneg":                          # Lemma S claimed from j = -1 (one block below the seam): false
                R.K1[0] = K1[0]; old = R.slack_cons
                R.slack_cons = lambda a, b, c: [x if x != R.slack_forms(a, b, c)[2] else addc(x, 1) for x in old(a, b, c)]
                ok, leaves, certs, tot, bad = R.run("slack", quiet=True, stop_first=True, budget=60); R.slack_cons = old
            else:
                ok, leaves, certs, tot, bad = run(quiet=True, stop_first=True, budget=60)
            MUT.clear()
            print("mutation %-9s -> %s" % (mu, "ACCEPTED" if ok else "rejected %s" % (bad[0],)), flush=True)
