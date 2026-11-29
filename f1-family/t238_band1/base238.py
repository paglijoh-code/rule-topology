"""base238.py MODE : Theorem P2 (psi238's closed form Psi2 solves the TRUE table rule on rows 2n+2 <= a <= 3n+3, with the
reflection at d = 0 and rows a < 0 read as 0) for EVERY n = 6M+5, M >= 1, with T44's exact prover lp44.  Together with
T235's Theorem P (rows a <= 2n+1) this gives X = Psi2 on rows a < 2m + h.  Johnny Paglino, 2026-11-28.  Track T238.

Reuses base235 (its symbolic Psi on rows <= 2n+1, Fval, comb, normmod, the lp44 forms (c, M, A, Q, R)); base235 is imported,
not edited.  New classes: RN2 (a = 2n+2), RS2 (a = 2n+3), B2 (a = 2h + 3A + alpha, 0 <= i = 3A + alpha <= n-1).
Cases: class x alpha x beta x rho (B2: 27; RN2, RS2: 9 each) on the zone 0 <= J <= Z(a) = a.  Right of the zone (J > a)
every read is an F block (all rows a' < a have Fs(a') <= a' + 1 <= a < J - 1 + 1, and Fs2(a) <= a - h), the cell is F, every
row a - s >= 0 and J >= 2, so the rule there is T44's bulk rule for F (RESULT.md section 2).
Every residue mod 3 used is that of a form whose unknown coefficients are multiples of 3 (lp44.mod3 asserts it).
 base238.py all          : prove all 45 cases
 base238.py sanity NMAX  : symbolic evaluator == psi238.psi2 and == the true X, and the rule holds, at every zone cell,
                           n = 11..NMAX
 base238.py mutate       : wrong closed forms must be rejected (each first shown to change Psi2 on the zone at n = 11, 17)"""
import sys, os
H = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, H); sys.path.insert(0, os.path.join(H, "../t235_corner")); sys.path.insert(0, os.path.join(H, "../t44_F1table"))
import lp44, base235 as P
from lp44 import add, sub, mul, addc, mod3, Conc
NV = 4; L = P.L; n_, N_, h_ = P.n_, P.N_, P.h_
ge, lt, eq, comb, normmod = P.ge, P.lt, P.eq, P.comb, P.normmod
MUT = set()
TWO_N2 = addc(mul(n_, 2), 2)
def psi2(o, a, J, r):
    if lt(o, a, TWO_N2): return P.psi(o, a, J, r)                          # rows <= 2n+1: T235's Psi
    if ge(o, a, add(mul(h_, 3), L(-2))): raise AssertionError("read beyond row 3n+3")
    if eq(o, a, TWO_N2):                                                    # row 2n+2
        if "rn2" not in MUT and ge(o, J, addc(N_, 1)) and ge(o, addc(n_, -4), J):
            k = mod3(J)
            if k == 0: return comb(o, addc(n_, -5), r)
            if k == 1: return comb(o, addc(n_, -6), r)
        return P.psi(o, n_, J, r)
    if eq(o, a, addc(TWO_N2, 1)):                                           # row 2n+3
        k = mod3(J)
        if "rs2a" not in MUT and k == 0 and ge(o, addc(n_, -5), J) and eq(o, r, addc(n_, -3)): return True
        if "rs2b" not in MUT and k == 1 and ge(o, J, addc(N_, 1)) and ge(o, addc(n_, -4), J) and eq(o, r, addc(n_, -4)):
            return True
        return P.psi(o, addc(n_, 1), J, r)
    i = sub(a, mul(h_, 2))                                                  # rows 2h + i, 0 <= i <= n-1
    if "noK" not in MUT and eq(o, J, sub(a, add(h_, addc(N_, 5)))):
        return (ge(o, r, L(3)) and ge(o, addc(n_, -8), r) and mod3(r) == 0) or eq(o, r, addc(n_, -1))
    if eq(o, J, sub(a, add(h_, addc(N_, 4)))):
        if "C2T" in MUT: return comb(o, L(-2), r) and not eq(o, r, addc(n_, -3))
        return comb(o, L(-2), r)
    if "row0" not in MUT and eq(o, i, L(0)) and mod3(J) == 0 and ge(o, addc(N_, -2), J):
        k = mod3(r)
        if k == 0: return ge(o, r, L(3)) and ge(o, addc(mul(J, 2), -3), r)
        if k == 1: return ge(o, r, addc(mul(J, 2), 1)) and ge(o, addc(n_, -7), r) or eq(o, r, addc(n_, -1))
        return False
    if "bar4" not in MUT and eq(o, i, addc(n_, -4)) and ge(o, addc(N_, -3), J):
        if ge(o, addc(N_, -4), J): return comb(o, addc(mul(J, 2), 5), r)
        return comb(o, L(-1), r)
    if "bar1" not in MUT and eq(o, i, addc(n_, -1)) and ge(o, J, N_) and ge(o, addc(n_, -5), J):
        k = mod3(J)
        if k == 2: return comb(o, addc(n_, -5), r)
        if k == 0: return comb(o, addc(n_, -6), r)
    return P.psi(o, sub(a, h_), J, r)
S1 = [L(1), L(2), n_, addc(n_, 1)]
def cellval(o, a, J, r):
    r2, k = normmod(o, r, n_); J2 = addc(J, -k)
    if eq(o, r2, L(0)): return False
    return psi2(o, a, J2, r2)
def rule(a, J, r):
    def prop(o):
        me = psi2(o, a, J, r); live = False
        for s in S1:
            if eq(o, J, L(0)) and lt(o, r, s):
                if "norefl" not in MUT and cellval(o, sub(add(a, r), s), L(0), sub(s, r)): live = True
            elif cellval(o, a, J, sub(r, s)): live = True
            if cellval(o, sub(a, s), J, add(r, s)): live = True
        return me == (ge(o, r, L(1)) and not live)
    return prop
CLASSES = ("RN2", "RS2", "B2")
def base_case(cls, al, be, rho):
    J = L(be, Q=3); r = L(rho, R=3)
    cons = [L(-1, M=1), J, r, sub(addc(n_, -1), r)]
    if cls == "RN2": a = TWO_N2; cons += [L(A=1), L(A=-1)]
    elif cls == "RS2": a = addc(TWO_N2, 1); cons += [L(A=1), L(A=-1)]
    else: i = L(al, A=3); a = add(mul(h_, 2), i); cons += [i, sub(addc(n_, -1), i)]
    cons += [sub(a, J)]                                                      # J <= Z(a) = a
    return (a, J, r), cons
def cases():
    for cls in CLASSES:
        for al in (range(3) if cls == "B2" else [0]):
            for be in range(3):
                for rho in range(3): yield cls, al, be, rho
def run_all(quiet=False):
    ok = True; leaves = certs = 0; tot = 0.0; nc = 0
    for cls, al, be, rho in cases():
        base, cons = base_case(cls, al, be, rho)
        res, fails, dt = lp44.prove(rule(*base), cons, NV)
        nc += 1; ok &= res in ("OK", "empty"); leaves += lp44.STAT["leaves"]; certs += lp44.STAT["cert"]; tot += dt
        if not quiet or res not in ("OK", "empty"):
            print("case %-3s alpha %d beta %d rho %d: %s leaves %d certs %d %.1fs" % (cls, al, be, rho, res, lp44.STAT["leaves"],
                  lp44.STAT["cert"], dt), flush=True)
            for cs, wit in fails[:2]: print("   failing witness (M,A,Q,R) =", tuple(str(v) for v in wit), flush=True)
    return ok, nc, leaves, certs, tot
def zone(n):
    M = (n - 5) // 6; h = n + 2
    for a in range(2 * n + 2, 3 * n + 4):
        if a == 2 * n + 2: cls, x = "RN2", 0
        elif a == 2 * n + 3: cls, x = "RS2", 0
        else: cls, x = "B2", a - 2 * h
        for J in range(a + 1):
            for r in range(n): yield cls, x % 3, J % 3, r % 3, (M, x // 3, J // 3, r // 3), a, J, r
def sanity(nmax):
    import psi238, corner235 as C
    for n in range(11, nmax + 1, 6):
        X = C.xcells(n, 3 * n + 4, n * (3 * n + 6)); cells = bad = badx = badr = 0; cache = {}
        for cls, al, be, rho, pt, a, J, r in zone(n):
            base, cons = base_case(cls, al, be, rho); o = Conc(pt); assert all(o.ge(c) for c in cons)
            if (a, J) not in cache: cache[(a, J)] = psi238.psi2(n, a, J)
            v = psi2(o, *base); cells += 1
            bad += v != bool(cache[(a, J)][r]); badx += v != bool(X[a, n * J + r]); badr += not rule(*base)(o)
        print("sanity n %d zone cells %d | evaluator != psi238.psi2 %d | evaluator != true X %d | rule failures %d"
              % (n, cells, bad, badx, badr), flush=True)
if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "all":
        ok, nc, lv, ce, t = run_all()
        print("Theorem P2:", "ALL OK" if ok else "SOME FAIL", "| cases", nc, "| leaves", lv, "infeasibility certificates", ce,
              "| %.1fs" % t)
    elif mode == "sanity": sanity(int(sys.argv[2]))
    elif mode == "mutate":
        for mu in ("rn2", "rs2a", "rs2b", "noK", "C2T", "row0", "bar4", "bar1", "norefl"):
            MUT.clear(); MUT.add(mu); diff = fail = 0
            for n in (11, 17):
                for cls, al, be, rho, pt, a, J, r in zone(n):
                    base, cons = base_case(cls, al, be, rho); o = Conc(pt)
                    v1 = psi2(o, *base); f1 = not rule(*base)(o)
                    MUT.discard(mu); v0 = psi2(o, *base); MUT.add(mu)
                    diff += v0 != v1; fail += f1
            try: ok = run_all(quiet=True)[0]
            except AssertionError: ok = False
            print("mutation %-7s changes %4d zone cells, concrete rule failures %4d (n = 11, 17) -> %s"
                  % (mu, diff, fail, "ACCEPTED" if ok else "rejected"), flush=True)
