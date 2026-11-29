"""round228.py MODE : the round field Gamma_k of T228 solves the F1 table rule, uniformly in n = 6M+5 and in the round k.
Author: Johnny Paglino, 2026-11-28.  Engine: m11/t44_F1table/lp44.py (exact, Farkas-certified); Phi's content and the comb
evaluator are T223's lat223.content / lat223.cellval, reused unchanged (their module constants are rebound to 6 unknowns).

Coordinates.  F1 = ({1,2,n,n+1}, n), N = (n-1)/2, h = n+2.  Block (a, J), i = a mod h.  Round k: Lam = lambda_{k-1} = N(k-1)+1,
seam coordinate j = J - Lam - i.  Phi_{k-1} coordinates v = a - J - a_f(k-1) + N - 1 = h q + s (0 <= s < h).
Facts used (by hand, RESULT.md section 2): a_f(k) = N + 1 - N k (mod h), so s = (-j-3) mod h; a_f(k) - a_f(k-1) = h (Lam + 3N - 1) - N,
so Phi_k's coordinates are  s_k = s + N - c h,  q_k = q - (Lam + 3N - 1) + c  (c in {0,1}); Lam = 1 (mod N) gives F's label
oddl(j) for i < n and evenl(j+2) for i >= n (as T226).  The out-front line J <= a - a_f(k-1) - (n+1)N is  v >= hN - 1,
and the row test  a - a_f(k-1) - (n+1)N >= cut_{k-1}(a)  is  v + j >= hN - 1 - 2[i >= n].
Gamma_k (lib228.gamcode):  new = line or row test;  new: Phi_k for j < t + N, F above;  not new: Phi_{k-1} for j < cs, F above,
  t = -2[i >= n], cs = N for i < n, -2 for i >= n.
Modes
 band   : THEOREM B  rule holds for Gamma_k at every cell with j in [-n-6, 2n+5], q >= -1, q <= Lam + 3N - 1  (27 cases)
 line   : THEOREM L  Psi = (Phi_k if v >= hN-1 else Phi_{k-1}) solves the rule (reflection reads included) at every cell with
          0 <= J <= Lam - 6, q >= -1, q <= Lam + 3N - 1  (9 cases)
 slack  : LEMMA S    Phi_k = F on blocks with i < n, j in [0, N), q_k in [-2, 0]  (Gamma_k = Gamma_{k+1} on the overlap)
 concrete NLIST : the evaluators at concrete points vs lib228.gamcode / phicode / Fcode (independent numpy builds)
 mutate : wrong round fields must be rejected
 K1 (env-free): the bound Lam >= (K1-1) N + 1 is set by --k1 (default 5)."""
import sys, os, time
HD = os.path.dirname(os.path.abspath(__file__))
for p in ("../t44_F1table", "../t223_lattice"): sys.path.insert(0, os.path.join(HD, p))
sys.path.insert(0, HD)
import lp44, lat223
from lp44 import add, sub, mul, addc, mod3, Conc
NV = 6
def L(c=0, M=0, R=0, I=0, V=0, q=0, Lam=0): return (c, M, R, I, V, q, Lam)
n_ = L(5, M=6); N_ = L(2, M=3); h_ = L(7, M=6)
lat223.L = lambda c=0, M=0, R=0, S=0, q=0, J=0: L(c, M, R, S, J, q, 0)      # only L(c) and L(-1) etc. are used inside lat223
lat223.n_, lat223.N_, lat223.h_ = n_, N_, h_
lat223.SS = [L(1), L(2), n_, addc(n_, 1)]
normmod, eq, le, content, comb, cellval = lat223.normmod, lat223.eq, lat223.le, lat223.content, lat223.comb, lat223.cellval
SS = [L(1), L(2), n_, addc(n_, 1)]
LAM = L(Lam=1)
K1 = [5]
MUT = set()
def ge(o, x, y): return o.ge(sub(x, y))
def line_test(o, q, s):
    """v = h q + s >= h N - 1  <=>  q >= N, or q = N - 1 and s = h - 1."""
    off = 1 if "line1" in MUT else 0
    if "lineq1" in MUT: return o.ge(addc(q, -1))
    if "lineh" in MUT: return o.ge(sub(q, addc(N_, -1)))         # line moved down by h - 1 rows: v >= h(N-1)
    if o.ge(sub(q, addc(N_, off))): return True
    return eq(o, q, addc(N_, off - 1)) and eq(o, s, addc(h_, -1))
def row_test(o, q, s, j, i):
    """v + j >= h N - 1 - 2[i >= n], as  h q + (s + j) >= h N - 1 - 2[i>=n]; s + j normalised mod h (j bounded)."""
    e = L(-2) if o.ge(sub(i, n_)) else L(0)
    if "row0" in MUT: e = L(0)
    w, kk = normmod(o, sub(add(s, j), e), h_)          # s + j - e = w - kk h,  0 <= w < h
    q2 = sub(q, L(kk))                                 # v + j - e = h q2 + w
    return o.ge(sub(q2, N_)) or (eq(o, q2, addc(N_, -1)) and eq(o, w, addc(h_, -1)))
def phik(o, q, s, J, r):
    s2, c = normmod(o, add(s, N_), h_)                 # s + N = s2 - c h, c in {0, -1}
    q2 = sub(sub(q, LAM), addc(mul(N_, 3), -1 + (1 if "qk1" in MUT else 0)))
    q2 = sub(q2, L(c))
    return cellval(o, q2, s2, J, r)
def Ffield(o, i, j, r):
    if o.ge(sub(sub(n_, i), L(1))):
        jj, _ = normmod(o, addc(j, 1 if "lab1" in MUT else 0), N_); m = addc(mul(jj, 2), -1)
    else:
        jj, _ = normmod(o, addc(j, 2), N_); m = addc(mul(jj, 2), -2)
    return comb(o, m, r)
def gam(o, q, s, J, i, j, r):
    """Gamma_k at block (q, s, J, i, j) (j = J - Lam - i), residue r."""
    if not o.ge(addc(r, -1)): return False
    big_i = o.ge(sub(i, n_))
    t = L(-2) if big_i else L(0)
    new = line_test(o, q, s) or ("norow" not in MUT and row_test(o, q, s, j, i))
    if "nonew" in MUT: new = False
    if new:
        cutoff = add(t, N_) if "cutk" not in MUT else t
        if o.ge(sub(sub(cutoff, j), L(1))): return phik(o, q, s, J, r)
        return Ffield(o, i, j, r)
    cs = L(-2) if big_i else (N_ if "cs0" not in MUT else L(0))
    if o.ge(sub(sub(cs, j), L(1))): return cellval(o, q, s, J, r)
    return Ffield(o, i, j, r)
def psi(o, q, s, J, r):
    if not o.ge(addc(r, -1)): return False
    if line_test(o, q, s) and "nonew" not in MUT: return phik(o, q, s, J, r)
    return cellval(o, q, s, J, r)

# ---------- reads
def reads_band(o, q, s, J, i, j, r):
    out = []
    for e in SS:
        if "drop%d" % SS.index(e) in MUT: continue
        r2, k = normmod(o, sub(r, e), n_)                    # (a, d-e): J' = J - k, v' = v + k
        s2, kq = normmod(o, add(s, L(k)), h_)
        out.append((sub(q, L(kq)), s2, sub(J, L(k)), i, sub(j, L(k)), r2))
        i2, ki = normmod(o, sub(i, e), h_)                   # (a-e, d+e)
        r2, k = normmod(o, add(r, e), n_)
        s2, kq = normmod(o, add(sub(s, e), L(k)), h_)
        j2 = add(sub(j, L(k)), sub(e, mul(h_, ki)))
        out.append((sub(q, L(kq)), s2, sub(J, L(k)), i2, j2, r2))
    return out
def rule_band(o, q, s, J, i, j, r):
    if not o.ge(addc(r, -1)): return False
    for blk in reads_band(o, q, s, J, i, j, r):
        if gam(o, *blk): return False
    return True
def read_line(o, q, s, J, r, da, dd):
    r2, kJ = normmod(o, add(r, dd), n_)
    J2 = add(J, L(-kJ))
    if not o.ge(J2): return None
    s2, kq = normmod(o, add(s, add(da, L(kJ))), h_)
    return psi(o, sub(q, L(kq)), s2, J2, r2)
def rule_line(o, q, s, J, r):
    if not o.ge(addc(r, -1)): return False
    for e in SS:
        if "drop%d" % SS.index(e) in MUT: continue
        v = read_line(o, q, s, J, r, L(0), mul(e, -1))
        if v is None:
            v = read_line(o, q, s, J, r, sub(r, e), sub(sub(e, r), r))   # reflection (lat223.rule): d < e forces J = 0
        if v: return False
        if read_line(o, q, s, J, r, mul(e, -1), e): return False
    return True

# ---------- theorems
def band_forms(rho, iota, theta):
    r = L(rho, R=3); i = L(iota, I=3); j = L(theta, V=3); q = L(q=1)
    return r, i, j, q
def band_prop(rho, iota, theta):
    r, i, j, q = band_forms(rho, iota, theta)
    J = add(add(LAM, i), j)
    def prop(o):
        s, _ = normmod(o, sub(L(-3), j), h_)
        return gam(o, q, s, J, i, j, r) == rule_band(o, q, s, J, i, j, r)
    return prop
def common_cons():
    return [L(-1, M=1), sub(LAM, addc(mul(N_, K1[0] - 1), 1)), addc(L(q=1), 1), sub(add(LAM, addc(mul(N_, 3), -1)), L(q=1))]
def band_cons(rho, iota, theta):
    r, i, j, q = band_forms(rho, iota, theta)
    return common_cons() + [r, sub(addc(n_, -1), r), i, sub(addc(h_, -1), i), add(j, addc(n_, 6)), sub(addc(mul(n_, 2), 5), j)]
def line_forms(rho, theta):
    r = L(rho, R=3); s = L(theta, I=3); J = L(V=1); q = L(q=1)
    return r, s, J, q
def line_prop(rho, theta):
    r, s, J, q = line_forms(rho, theta)
    return lambda o: psi(o, q, s, J, r) == rule_line(o, q, s, J, r)
def line_cons(rho, theta):
    r, s, J, q = line_forms(rho, theta)
    return common_cons() + [r, sub(addc(n_, -1), r), s, sub(addc(h_, -1), s), J, sub(addc(LAM, -6), J)]
def slack_forms(rho, iota, theta):
    r = L(rho, R=3); i = L(iota, I=3); j = L(theta, V=3); q = L(q=1)
    return r, i, j, q
def slack_prop(rho, iota, theta):
    r, i, j, q = slack_forms(rho, iota, theta)
    def prop(o):
        s, _ = normmod(o, sub(L(-3), j), h_)
        J = add(add(LAM, i), j)                       # Lam here is lambda_k of Phi_k's own round; J >= Lam - ... is converted
        return cellval(o, q, s, J, r) == Ffield(o, i, j, r)
    return prop
def slack_cons(rho, iota, theta):
    r, i, j, q = slack_forms(rho, iota, theta)
    return [L(-1, M=1), sub(LAM, addc(mul(N_, K1[0]), 1)), r, sub(addc(n_, -1), r), i, sub(addc(n_, -1), i), j,
            sub(addc(N_, -1 + (1 if "slackwide" in MUT else 0)), j), addc(L(q=1), 2), mul(L(q=1), -1)]

def run(kind, quiet=False, stop_first=False, budget=0):
    cases = [(a, b, c) for a in range(3) for b in range(3) for c in range(3)] if kind != "line" else [(a, b) for a in range(3) for b in range(3)]
    P = {"band": (band_prop, band_cons), "line": (line_prop, line_cons), "slack": (slack_prop, slack_cons)}[kind]
    ok = True; leaves = certs = 0; tot = 0.0; bad = []
    for cs in cases:
        b = time.process_time() + budget if budget else 0
        try: res, fails, dt = lp44.prove(P[0](*cs), P[1](*cs), NV, b)
        except TimeoutError: res, fails, dt = "TIMEOUT", [], budget
        tot += dt; leaves += lp44.STAT["leaves"]; certs += lp44.STAT["cert"]; ok &= res in ("OK", "empty")
        if not quiet:
            print("%s case %s %s leaves %d LPs %d certs %d %.2fs" % (kind, cs, res, lp44.STAT["leaves"], lp44.STAT["lp"], lp44.STAT["cert"], dt), flush=True)
            for c_, wit in fails[:2]: print("   failing witness (M,R,I,V,q,Lam) =", tuple(str(v) for v in wit))
        if res not in ("OK", "empty"):
            bad.append((cs, res))
            if stop_first: break
    return ok, leaves, certs, tot, bad

# ---------- concrete: evaluators vs the numpy builds of lib228 (independent code: phi223 branch order, Fform.F_label)
def concrete(n, k, nq=3, quiet=True):
    import numpy as np, lib228
    M = (n - 5) // 6; N = (n - 1) // 2; h = n + 2; Lam = N * (k - 1) + 1; afm = lib228.af_rec(n, k - 1)
    bad = cnt = 0
    def blockcode(a, J): return int(lib228.gamcode(n, k, np.array([[a]]), np.array([[J]]))[0, 0])
    def psicode(a, J):
        v = a - J - afm + N - 1
        af = lib228.af_rec(n, k) if v >= h * N - 1 else afm
        return int(lib228.phicode(n, af, np.array([[a]]), np.array([[J]]))[0, 0])
    # band points: q in a few ranges, all i, j, r
    qs = list(range(-1, nq)) + list(range(N - 2, N + 2)) + [Lam // 2, Lam + 3 * N - 2, Lam + 3 * N - 1]
    for q in qs:
        for i in range(h):
            for j in range(-n - 6, 2 * n + 6):
                J = Lam + i + j; s = (-j - 3) % h; a = J + afm - N + 1 + h * q + s
                assert a % h == i
                code = blockcode(a, J)
                for r in range(n):
                    o = Conc((M, r // 3, i // 3, j // 3, q, Lam)); cnt += 1
                    ri, ii, jj, qq = band_forms(r % 3, i % 3, j % 3)
                    sv, _ = normmod(o, sub(L(-3), jj), h_)
                    ev = gam(o, qq, sv, add(add(LAM, ii), jj), ii, jj, ri)
                    if ev != bool(code >> r & 1): bad += 1
    lb = lc = 0
    for q in qs:
        for s in range(h):
            for J in range(0, min(Lam - 5, 3 * N)):
                a = J + afm - N + 1 + h * q + s
                code = psicode(a, J)
                for r in range(n):
                    o = Conc((M, r // 3, s // 3, J, q, Lam)); lc += 1
                    rr, ss, JJ, qq = line_forms(r % 3, s % 3)
                    if psi(o, qq, ss, JJ, rr) != bool(code >> r & 1): lb += 1
    return bad, cnt, lb, lc
def grid(n, k, rows=None):
    """independent numpy rule check on lib228.gamcode over the round-k core (q_{k-1} >= -1, q_k <= 0), all J < cut_k + 3n."""
    import numpy as np, lib228
    N = (n - 1) // 2; h = n + 2; afm, af = lib228.af_rec(n, k - 1), lib228.af_rec(n, k)
    JM = lib228.cut(n, k, np.array(0)) + 3 * n
    a0 = afm - N + 1 - h; a1 = af + JM + h + 2                   # covers q_{k-1} >= -1 at J = 0 and q_k <= 0 up to JM
    A = np.arange(a0 - n - 2, a1)[:, None] + 0 * np.arange(JM + 3)[None, :]; Jg = 0 * A + np.arange(JM + 3)[None, :]
    C = lib228.gamcode(n, k, A, Jg)
    def bit(a, d):
        J, r = d // n, d % n
        return (C[a - (a0 - n - 2), J] >> r) & 1
    bad = cells = 0
    full = (1 << n) - 1
    for a in range(a0, a1):
        x = a - afm
        for J in range(JM):
            v = a - J - afm + N - 1; vk = a - J - af + N - 1
            if v < -h or vk >= h: continue                         # core: q_{k-1} >= -1, q_k <= 0
            got = int(C[a - (a0 - n - 2), J]); pred = 0
            for r in range(1, n):
                d = n * J + r; z = True
                for s in (1, 2, n, n + 1):
                    if d >= s: rd = bit(a, d - s)
                    else: rd = bit(a + d - s, s - d)
                    if rd or bit(a - s, d + s): z = False; break
                if z: pred |= 1 << r
            cells += n; bad += bin(pred ^ got).count("1")
    return bad, cells

MUTANTS = ("line1", "lineq1", "lineh", "row0", "norow", "nonew", "cutk", "cs0", "qk1", "lab1", "drop0", "drop3")
if __name__ == "__main__":
    args = [x for x in sys.argv[1:] if not x.startswith("--")]
    for x in sys.argv[1:]:
        if x.startswith("--k1="): K1[0] = int(x[5:])
    mode = args[0]
    if mode in ("band", "line", "slack"):
        ok, leaves, certs, tot, bad = run(mode)
        print("THEOREM %s (K1=%d): %s" % (mode.upper(), K1[0], "ALL OK" if ok else "SOME FAIL %s" % bad), "| leaves", leaves, "certificates", certs, "| %.1fs" % tot)
    elif mode == "concrete":
        t0 = time.process_time()
        for n in map(int, args[1].split(",")):
            for k in (K1[0], K1[0] + 1, K1[0] + 3):
                b, c, lb, lc = concrete(n, k)
                print("n=%d k=%d band evaluator vs gamcode: %d of %d | line evaluator vs phicode: %d of %d" % (n, k, b, c, lb, lc), flush=True)
        print("cpu %.1fs" % (time.process_time() - t0))
    elif mode == "grid":
        t0 = time.process_time()
        for n in map(int, args[1].split(",")):
            for k in map(int, args[2].split(",")):
                b, c = grid(n, k)
                print("n=%d k=%d: Gamma_k vs rule on its core: %d failing of %d cells" % (n, k, b, c), flush=True)
        print("cpu %.1fs" % (time.process_time() - t0))
    elif mode == "mutate":
        for mu in args[1].split(",") if len(args) > 1 else MUTANTS:
            MUT.clear(); MUT.add(mu)
            cb, cc, clb, clc = concrete(11, 6)
            res = ["field changed at n=11,k=6: band %d, line %d evaluations" % (cb, clb)]
            for kind in ("band", "line"):
                ok, leaves, certs, tot, bad = run(kind, quiet=True, stop_first=True, budget=40)
                res.append("%s %s" % (kind, "ACCEPTED" if ok else "rejected %s" % (bad[0],)))
            MUT.clear()
            print("mutation %-7s -> %s" % (mu, " | ".join(res)), flush=True)
