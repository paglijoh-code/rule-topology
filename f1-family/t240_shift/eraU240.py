"""eraU240.py MODE : Theorem U (transfer over eras A and B of the k = 1 band of the F1 true table), for EVERY n = 6M+5,
M >= 1, with T44's exact prover lp44.  Johnny Paglino, 2026-11-28.  Track T240.

Family: Psi_b = Psi^A_b (psiA240) for 2 <= b <= N+1, and Psi_b = Psi^B_b (psiB240, plus the last bar row: row i < b carries
C(2t) for 0 <= t <= N-2, which only matters for b = 1, i = 0) for -(N-3) <= b <= 1.  Period P = 3N + 1 - b.
Statement proved here (the lp44 part): if the h rows above a period carry Psi_{b+1} and the period itself carries Psi_b, with
-(N-3) <= b <= N, then every cell of the period with J <= 4N+3 satisfies the true-table rule (same rule as eraA240).
Unknowns (M, A, Q, R, B): n = 6M+5, i = 3A + alpha, J = 3Q + beta, r = 3R + rho, b = 3B + gamma (the track labels n-8+2b,
n-6+2b need b mod 3).  135 cases.
 eraU240.py all          : prove all cases
 eraU240.py right        : the same rule for 4N+4 <= J <= 5N+3 (there Psi = F in every read; F has period N in J, so this
                           covers all J >= 4N+4)
 eraU240.py sanity NMAX  : evaluator == true X at every zone cell of every period P = 2N+1 .. 4N-2, and the rule there
 eraU240.py mutate       : wrong forms must be rejected"""
import sys, os, time
H = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, H); sys.path.insert(0, os.path.join(H, "../t44_F1table"))
import lp44, eraA240 as EA
from lp44 import add, sub, mul, addc, mod3, Conc
from eraA240 import L, n_, N_, h_, ge, lt, eq, normmod, comb, oddl, Fval, S1, NV
MUT = EA.MUT
def Wc(o, m, r):
    """W(m): r >= 1 and ((r = m mod 3 and r <= m) or (r = m+1 mod 3 and r >= m+7))."""
    if not o.ge(addc(r, -1)): return False
    if mod3(sub(r, m)) == 0 and o.ge(sub(m, r)): return True
    return mod3(sub(sub(r, m), L(1))) == 0 and o.ge(sub(r, addc(m, 7 if "wgap" not in MUT else 4)))
def psi(o, i, J, r, b):
    if lt(o, i, L(0)): i = add(i, h_); b = addc(b, 1)
    if ge(o, b, L(2)): return EA.psi(o, i, J, r, b)
    t = sub(J, i); T = addc(add(b, mul(N_, 2)), -1 if "uptrack" not in MUT else 0); tau = addc(b, -5 if "track" not in MUT else -4)
    beta = addc(add(h_, b), -1 if "beta" not in MUT else 0)
    if ge(o, L(-2), t):
        if ge(o, sub(L(-5), N_), t):
            if ge(o, i, beta): return comb(o, oddl(o, addc(add(t, h_), 2)), r)
            return comb(o, mul(add(h_, t), 2), r)
        if eq(o, t, sub(L(-4), N_)): return comb(o, L(-2), r)
        if eq(o, t, sub(L(-3), N_)): return comb(o, L(-3), r)
        if lt(o, t, tau): return comb(o, oddl(o, addc(t, 2)), r)
        if eq(o, t, tau): return Wc(o, addc(add(n_, mul(b, 2)), -8 if "wlab" not in MUT else -5), r)
        if ge(o, L(-5), t): return comb(o, mul(addc(add(t, N_), 3), 2), r)
        if eq(o, t, L(-4)): return comb(o, L(-2), r)
        if eq(o, t, L(-3)): return comb(o, L(-3), r)
        return comb(o, L(-1), r)
    if eq(o, i, n_):
        if ge(o, addc(N_, -2), t): return comb(o, oddl(o, addc(t, 2)), r)
        return Fval(o, i, J, r)
    if eq(o, i, addc(n_, 1)):
        if ge(o, addc(mul(N_, 2), -2), t): return comb(o, oddl(o, addc(t, 2)), r)
        return Fval(o, i, J, r)
    if ge(o, addc(N_, -2), t):
        if lt(o, i, b) and "lastbar" not in MUT: return comb(o, mul(t, 2), r)       # only b = 1, i = 0 (then t = J >= 0)
        return comb(o, oddl(o, addc(t, 2)), r)
    if eq(o, t, addc(N_, -1)): return comb(o, L(-2), r)
    if ge(o, addc(n_, -2), i):
        if eq(o, t, N_): return comb(o, L(-3), r)
        if lt(o, t, T): return Fval(o, i, J, r)
        if eq(o, t, T): return Wc(o, addc(add(n_, mul(b, 2)), -6), r)
    if ge(o, addc(mul(N_, 2), -2), t): return comb(o, mul(sub(t, N_), 2), r)
    if eq(o, t, addc(mul(N_, 2), -1)): return comb(o, L(-2), r)
    if eq(o, t, mul(N_, 2)): return comb(o, L(-3), r)
    return Fval(o, i, J, r)
def cellval(o, i, J, r, b):
    r2, k = normmod(o, r, n_); J2 = addc(J, -k)
    if eq(o, r2, L(0)): return False
    return psi(o, i, J2, r2, b)
def rule(i, J, r, b):
    def prop(o):
        me = psi(o, i, J, r, b); live = False
        for s in S1:
            if eq(o, J, L(0)) and lt(o, r, s):
                if "norefl" not in MUT and cellval(o, sub(add(i, r), s), L(0), sub(s, r), b): live = True
            elif cellval(o, i, J, sub(r, s), b): live = True
            if cellval(o, sub(i, s), J, add(r, s), b): live = True
        return me == (ge(o, r, L(1)) and not live)
    return prop
RIGHT = [False]
def base_case(cls, al, be, rho, ga):
    J = L(be, Q=3); r = L(rho, R=3); b = L(ga, B=3)
    Jlo, Jhi = (addc(mul(N_, 4), 4), addc(mul(N_, 5), 3)) if RIGHT[0] else (L(0), addc(mul(N_, 4), 3))
    cons = [L(-1, M=1), sub(J, Jlo), sub(Jhi, J), r, sub(addc(n_, -1), r), addc(add(b, N_), -3), sub(N_, b)]
    if cls == "REG": i = L(al, A=3); cons += [i, sub(addc(n_, -1), i)]
    elif cls == "RN": i = n_; cons += [L(A=1), L(A=-1)]
    else: i = addc(n_, 1); cons += [L(A=1), L(A=-1)]
    return (i, J, r, b), cons
def cases():
    for cls in ("REG", "RN", "RS"):
        for al in (range(3) if cls == "REG" else [0]):
            for be in range(3):
                for rho in range(3):
                    for ga in range(3): yield cls, al, be, rho, ga
def run_all(quiet=False, only=None):
    ok = True; leaves = certs = nc = 0; tot = 0.0
    for k, (cls, al, be, rho, ga) in enumerate(cases()):
        if only is not None and k % only[1] != only[0]: continue
        base, cons = base_case(cls, al, be, rho, ga)
        res, fails, dt = lp44.prove(rule(*base), cons, NV, 0)
        nc += 1; ok &= res == "OK"; leaves += lp44.STAT["leaves"]; certs += lp44.STAT["cert"]; tot += dt
        if not quiet or res != "OK":
            print("case %-3s alpha %d beta %d rho %d gamma %d: %s leaves %d certs %d %.1fs" % (cls, al, be, rho, ga, res,
                  lp44.STAT["leaves"], lp44.STAT["cert"], dt), flush=True)
            for cs, wit in fails[:2]: print("   failing witness (M,A,Q,R,B) =", tuple(str(v) for v in wit), flush=True)
        if quiet and not ok: break
    return ok, nc, leaves, certs, tot
def zone(n):
    N = (n - 1) // 2; M = (n - 5) // 6
    for b in range(-(N - 3), N + 1):
        for i in range(n + 2):
            cls, x = ("REG", i) if i <= n - 1 else (("RN", 0) if i == n else ("RS", 0))
            for J in range(4 * N + 4):
                for r in range(n):
                    yield cls, x % 3, J % 3, r % 3, b % 3, (M, x // 3, J // 3, r // 3, b // 3), b, i, J, r
def sanity(nmax):
    import lib240 as Q
    for n in range(11, nmax + 1, 6):
        N = (n - 1) // 2; h = n + 2; t0 = time.process_time()
        X = Q.C.xcells(n, h * (4 * N - 1), n * (4 * N + 6)); cells = badx = badr = 0
        for cls, al, be, rho, ga, pt, b, i, J, r in zone(n):
            base, cons = base_case(cls, al, be, rho, ga); o = Conc(pt); assert all(o.ge(c) for c in cons)
            v = psi(o, *base); cells += 1; P = 3 * N + 1 - b
            badx += v != bool(X[h * P + i, n * J + r]); badr += not rule(*base)(o)
        print("sanity n %d periods P = %d..%d (b = %d..%d), zone cells %d | evaluator != true X %d | rule failures %d | cpu %.0fs"
              % (n, 2 * N + 1, 4 * N - 2, N, -(N - 3), cells, badx, badr, time.process_time() - t0), flush=True)
if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "all":
        only = (int(sys.argv[2]), int(sys.argv[3])) if len(sys.argv) > 3 else None
        ok, nc, lv, ce, t = run_all(only=only)
        print("Theorem U (lp44 part)%s:" % ("" if only is None else " slice %d of %d" % only), "ALL OK" if ok else "SOME FAIL",
              "| cases", nc, "| leaves", lv, "infeasibility certificates", ce, "| %.1fs" % t)
    elif mode == "right":
        RIGHT[0] = True; ok, nc, lv, ce, t = run_all(quiet=True)
        print("Right of the zone, 4N+4 <= J <= 5N+3 (one J-period of F):", "ALL OK" if ok else "SOME FAIL", "| cases", nc, "| leaves", lv,
              "infeasibility certificates", ce, "| %.1fs" % t)
    elif mode == "sanity": sanity(int(sys.argv[2]))
    elif mode == "mutate":
        for mu in sys.argv[2].split(",") if len(sys.argv) > 2 else ("left", "bar", "nobar2", "norefl", "wgap", "uptrack", "track", "beta", "wlab", "lastbar"):
            MUT.clear(); diff = fail = 0
            for cls, al, be, rho, ga, pt, b, i, J, r in zone(11):
                base, cons = base_case(cls, al, be, rho, ga); o = Conc(pt)
                v0 = psi(o, *base); MUT.add(mu); v1 = psi(o, *base); f1 = not rule(*base)(o); MUT.discard(mu)
                diff += v0 != v1; fail += f1
            MUT.add(mu); t0 = time.process_time()
            try: ok = run_all(quiet=True)[0]
            except AssertionError as e: ok = False
            print("mutation %-7s changes %5d zone cells, concrete rule failures %5d (n = 11) -> %s | %.0fs"
                  % (mu, diff, fail, "ACCEPTED" if ok else "rejected", time.process_time() - t0), flush=True)
        MUT.clear()
