"""eraA240.py MODE : Theorem A (transfer / shift relation on era A of the k = 1 band of the F1 true table), for EVERY
n = 6M+5, M >= 1, with T44's exact prover lp44.  Johnny Paglino, 2026-11-28.  Track T240.

Statement proved here (the lp44 part): let Psi^A_b be psiA240's closed form of one period (rows i = 0..n+1 relative to the
period start, all blocks J >= 0; bar row b; the row i = n-1 carries the second bar).  If the h rows above a period carry
Psi^A_{b+1} and the period itself carries Psi^A_b, with 2 <= b <= N, then every cell of the period with J <= 4N+3 satisfies the
true-table rule
   X(a,d) = [r != 0] and not OR_{s in {1,2,n,n+1}} ( X(a, d-s) if d >= s, else the reflection X(a+d-s, s-d) ;  X(a-s, d+s) ).
The rule is invariant under row shifts, so only RELATIVE rows enter: the period index P never appears, and no product of
unknowns is needed (the obstacle named in T238 section 4).  Unknowns (M, A, Q, R, B): n = 6M+5, i = 3A + alpha (class REG,
0 <= i <= n-1; classes RN, RS are the rows i = n, n+1), J = 3Q + beta, r = 3R + rho, b = B (free: b is only compared, never
used in a residue).  Every residue mod 3 used is that of a form whose unknown coefficients are multiples of 3 (lp44.mod3).
 eraA240.py all          : prove all 45 cases
 eraA240.py sanity NMAX  : evaluator == psiA240.psiA == true X at every zone cell of every era-A period, and the rule there
 eraA240.py mutate       : wrong forms must be rejected"""
import sys, os, time
H = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, H); sys.path.insert(0, os.path.join(H, "../t44_F1table"))
import lp44
from lp44 import add, sub, mul, addc, mod3, Conc
NV = 5
def L(c=0, M=0, A=0, Q=0, R=0, B=0): return (c, M, A, Q, R, B)
n_ = L(5, 6); N_ = L(2, 3); h_ = L(7, 6)
MUT = set()
ge = lambda o, x, y: o.ge(sub(x, y))                    # x >= y
lt = lambda o, x, y: o.ge(sub(sub(y, x), L(1)))         # x < y
def eq(o, x, y): return o.ge(sub(x, y)) and o.ge(sub(y, x))
def normmod(o, x, base, lo=0):
    k = 0
    while o.ge(sub(L(lo - 1), x)): x = add(x, base); k += 1
    while o.ge(sub(x, addc(base, lo))): x = sub(x, base); k -= 1
    return x, k
def comb(o, m, r):
    """Fform.comb: r >= 1 and ((r = m mod 3 and r <= m) or (r = m+1 mod 3 and r >= m+4))."""
    if not o.ge(addc(r, -1)): return False
    if mod3(sub(r, m)) == 0 and o.ge(sub(m, r)): return True
    return mod3(sub(sub(r, m), L(1))) == 0 and o.ge(sub(r, addc(m, 4)))
def oddl(o, k):
    k2, _ = normmod(o, k, N_); return addc(mul(k2, 2), -1)
def Fval(o, i, J, r):
    if lt(o, i, n_):
        w, _ = normmod(o, sub(sub(J, i), L(1)), N_); return comb(o, addc(mul(w, 2), -1), r)
    sh = 0 if eq(o, i, n_) else -1
    w, _ = normmod(o, addc(J, sh), N_); return comb(o, addc(mul(w, 2), -2), r)
def psi(o, i, J, r, b):
    """Psi^A at relative row i in [-(n+1), n+1] (i < 0: the period above, bar b+1), block J >= 0, residue 0 <= r < n."""
    if lt(o, i, L(0)): i = add(i, h_); b = addc(b, 1)
    t = sub(J, i)
    if ge(o, L(-2), t):                                                        # LEFT
        if ge(o, sub(L(-5), N_), t): return comb(o, mul(add(h_, t), 2) if "left" not in MUT else addc(mul(add(h_, t), 2), 2), r)
        if eq(o, t, sub(L(-4), N_)): return comb(o, L(-2), r)
        if eq(o, t, sub(L(-3), N_)): return comb(o, L(-3), r)
        return comb(o, oddl(o, addc(t, 2)), r)
    if eq(o, i, n_):
        if ge(o, addc(N_, -2), t): return comb(o, oddl(o, addc(t, 2)), r)
        return Fval(o, i, J, r)
    if eq(o, i, addc(n_, 1)):
        if ge(o, addc(mul(N_, 2), -2 if "rs" not in MUT else -3), t): return comb(o, oddl(o, addc(t, 2)), r)
        return Fval(o, i, J, r)
    if ge(o, addc(N_, -2), t):
        if ge(o, i, b if "bar" not in MUT else addc(b, 1)): return comb(o, oddl(o, addc(t, 2)), r)
        if eq(o, t, L(-1)): return comb(o, L(-2) if "tm1" not in MUT else L(-1), r)
        return comb(o, mul(t, 2), r)
    if eq(o, t, addc(N_, -1)): return comb(o, L(-2), r)
    if eq(o, i, addc(n_, -1)) and "nobar2" not in MUT:
        if ge(o, addc(mul(N_, 2), -2), t): return comb(o, mul(sub(t, N_), 2), r)
        if eq(o, t, addc(mul(N_, 2), -1)): return comb(o, L(-2), r)
        if eq(o, t, mul(N_, 2)): return comb(o, L(-3), r)
        return Fval(o, i, J, r)
    if eq(o, t, N_): return comb(o, L(-3), r)
    return Fval(o, i, J, r)
S1 = [L(1), L(2), n_, addc(n_, 1)]
def cellval(o, i, J, r, b):
    r2, k = normmod(o, r, n_); J2 = addc(J, -k)
    if eq(o, r2, L(0)): return False
    return psi(o, i, J2, r2, b)
def rule(i, J, r, b):
    def prop(o):
        me = psi(o, i, J, r, b); live = False
        for s in S1:
            if eq(o, J, L(0)) and lt(o, r, s):                                 # reflection (a + d - s, s - d), d = r
                if "norefl" not in MUT and cellval(o, sub(add(i, r), s), L(0), sub(s, r), b): live = True
            elif cellval(o, i, J, sub(r, s), b): live = True
            if cellval(o, sub(i, s), J, add(r, s), b): live = True
        return me == (ge(o, r, L(1)) and not live)
    return prop
def base_case(cls, al, be, rho):
    J = L(be, Q=3); r = L(rho, R=3); b = L(B=1)
    cons = [L(-1, M=1), J, sub(addc(mul(N_, 4), 3), J), r, sub(addc(n_, -1), r), addc(b, -2), sub(N_, b)]
    if cls == "REG": i = L(al, A=3); cons += [i, sub(addc(n_, -1), i)]
    elif cls == "RN": i = n_; cons += [L(A=1), L(A=-1)]
    else: i = addc(n_, 1); cons += [L(A=1), L(A=-1)]
    return (i, J, r, b), cons
def cases():
    for cls in ("REG", "RN", "RS"):
        for al in (range(3) if cls == "REG" else [0]):
            for be in range(3):
                for rho in range(3): yield cls, al, be, rho
def run_all(quiet=False, budget=0):
    ok = True; leaves = certs = nc = 0; tot = 0.0
    for cls, al, be, rho in cases():
        base, cons = base_case(cls, al, be, rho)
        res, fails, dt = lp44.prove(rule(*base), cons, NV, budget)
        nc += 1; ok &= res in ("OK", "empty"); leaves += lp44.STAT["leaves"]; certs += lp44.STAT["cert"]; tot += dt
        if not quiet or res not in ("OK", "empty"):
            print("case %-3s alpha %d beta %d rho %d: %s leaves %d certs %d %.1fs" % (cls, al, be, rho, res, lp44.STAT["leaves"],
                  lp44.STAT["cert"], dt), flush=True)
            for cs, wit in fails[:2]: print("   failing witness (M,A,Q,R,B) =", tuple(str(v) for v in wit), flush=True)
        if quiet and not ok: break
    return ok, nc, leaves, certs, tot
def zone(n, bs=None):
    N = (n - 1) // 2; M = (n - 5) // 6
    for b in (bs or range(2, N + 1)):
        for i in range(n + 2):
            cls, x = ("REG", i) if i <= n - 1 else (("RN", 0) if i == n else ("RS", 0))
            for J in range(4 * N + 4):
                for r in range(n):
                    yield cls, x % 3, J % 3, r % 3, (M, x // 3, J // 3, r // 3, b), b, i, J, r
def sanity(nmax):
    import numpy as np, psiA240 as PA, lib240 as Q
    for n in range(11, nmax + 1, 6):
        N = (n - 1) // 2; h = n + 2; t0 = time.process_time()
        X = Q.C.xcells(n, h * 3 * N, n * (4 * N + 6)); rr = np.arange(n)
        cells = bad = badx = badr = 0; cache = {}
        for cls, al, be, rho, pt, b, i, J, r in zone(n):
            base, cons = base_case(cls, al, be, rho); o = Conc(pt); assert all(o.ge(c) for c in cons)
            if (b, i, J) not in cache: cache[(b, i, J)] = Q.Fform.comb(np.full(n, PA.psiA(n, b, True, i, J)), rr, n)
            v = psi(o, *base); cells += 1; P = 3 * N + 1 - b
            bad += v != bool(cache[(b, i, J)][r]); badx += v != bool(X[h * P + i, n * J + r]); badr += not rule(*base)(o)
        print("sanity n %d era-A periods b = 2..%d, zone cells %d | evaluator != psiA240 %d | evaluator != true X %d | rule failures %d"
              " | cpu %.0fs" % (n, N, cells, bad, badx, badr, time.process_time() - t0), flush=True)
if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "all":
        ok, nc, lv, ce, t = run_all()
        print("Theorem A (lp44 part):", "ALL OK" if ok else "SOME FAIL", "| cases", nc, "| leaves", lv, "infeasibility certificates", ce, "| %.1fs" % t)
    elif mode == "sanity": sanity(int(sys.argv[2]))
    elif mode == "mutate":
        for mu in ("left", "rs", "bar", "tm1", "nobar2", "norefl"):
            MUT.clear(); diff = fail = 0
            for n in (11, 17):
                N = (n - 1) // 2
                for cls, al, be, rho, pt, b, i, J, r in zone(n):
                    base, cons = base_case(cls, al, be, rho); o = Conc(pt)
                    v0 = psi(o, *base); MUT.add(mu); v1 = psi(o, *base); f1 = not rule(*base)(o); MUT.discard(mu)
                    diff += v0 != v1; fail += f1
            MUT.add(mu)
            try: ok = run_all(quiet=True)[0]
            except AssertionError as e: ok = False
            print("mutation %-7s changes %5d zone cells, concrete rule failures %5d (n = 11, 17) -> %s"
                  % (mu, diff, fail, "ACCEPTED" if ok else "rejected"), flush=True)
