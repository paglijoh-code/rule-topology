"""base235.py MODE : Theorem P (psi235's closed form Psi solves the TRUE table rule on the corner rows 0 <= a <= 2n+1, with the
reflection at d = 0 and rows a < 0 read as 0) for EVERY n = 6M+5, M >= 1, with T44's exact prover lp44.
Johnny Paglino, 2026-11-28.  Track T235.

Rule (T223 section 1): Psi(a,d) = [r != 0] and not OR_{s in {1,2,n,n+1}} of
   Psi(a, d-s) if d >= s;  Psi(a+d-s, s-d) if d < s (reflection);  Psi(a-s, d+s);   rows a < 0 read 0.
Unknowns (M, A, Q, R): n = 6M+5; row a = 3A + alpha (class TOP, 0 <= a <= n-1) or a = h + 3A + alpha (class BOT,
n+2 <= a <= 2n+1); rows a = n, n+1 are classes RN, RS (A unused); block J = 3Q + beta; residue r = 3R + rho.
Cases: class x alpha x beta x rho (TOP, BOT: 27 each; RN, RS: 9 each), on the zone 0 <= J <= Z(a), where
Fs(a) = f(a) for a <= n+1 (f = psi235.front, f(n+1) = n) and Fs(a) = a - N - 2 on BOT rows (Psi = F for J >= Fs(a)), and
Z(a) = Fs(a) + 1 on rows a <= n+1, Z(a) = a on BOT rows (>= Fs(a) + 1 and >= n + 1, so that rows n+2, n+3, which read the
non-F blocks J < n of rows n, n+1, are inside the zone).  Right of the zone every read is an F block, so the rule there is
T234's (TOP) (rows a <= n, proved for all n by top235.py) or T44's bulk rule (rows a >= n+1, where every read a - s >= 0);
that hand step is in RESULT.md section 2.
Every residue mod 3 used is that of a form whose unknown coefficients are multiples of 3 (lp44.mod3 asserts it).
 base235.py all          : prove all 72 cases
 base235.py sanity NMAX  : the symbolic evaluator at concrete points == psi235.psi, and the rule at concrete points == a direct
                           check against the true table X, on the zone, n = 11..NMAX
 base235.py mutate       : wrong closed forms must be rejected (each first shown to change Psi on the zone at n = 11, 17)"""
import sys, os, time
H = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, H); sys.path.insert(0, os.path.join(H, "../t44_F1table"))
import lp44, bulk44 as B
from lp44 import add, sub, mul, addc, mod3, Conc
NV = 4
def L(c=0, M=0, A=0, Q=0, R=0): return (c, M, A, Q, R)
n_ = B.n_; N_ = B.N_; h_ = B.h_
MUT = set()
ge = lambda o, x, y: o.ge(sub(x, y))                    # x >= y
lt = lambda o, x, y: o.ge(sub(sub(y, x), L(1)))         # x < y
eq = B.eq
def comb(o, m, r): return B.comb(o, m, r)
def normmod(o, x, base, lo=0): return B.normmod(o, x, base, lo)

def Fval(o, i, J, r):
    """F at a row with i = a mod h (a form, 0 <= i <= n+1 known), block J, residue r (0 <= r < n)."""
    if lt(o, i, n_):
        w, _ = normmod(o, sub(sub(J, i), L(1)), N_); return comb(o, addc(mul(w, 2), -1), r)
    sh = 0 if eq(o, i, n_) else -1
    w, _ = normmod(o, addc(J, sh), N_); return comb(o, addc(mul(w, 2), -2), r)
def Gof(o, a):
    if eq(o, a, n_): return L(-3)
    return addc(sub(n_, a), (-1, -2, 0)[mod3(a)] if "Gc" not in MUT else (-1, 0, -2)[mod3(a)])
def front(o, a): return addc(a, 1) if lt(o, a, n_) else addc(n_, -1)
def top(o, a, i, J, r):
    """Psi on rows 0 <= a <= n (a form); i = row used for F (a itself, or the BOT row's a mod h)."""
    if ge(o, J, front(o, a)): return Fval(o, i, J, r)
    g = add(Gof(o, a), mul(J, 2))
    if ge(o, addc(n_, -4), g): return comb(o, g, r)
    t = sub(a, J)
    if eq(o, t, L(0)): return comb(o, L(-3), r)
    k = mod3(t)
    if k == 1: return comb(o, L(-2), r)
    if k == 2: return comb(o, L(-1), r)
    return comb(o, addc(n_, -4), r)
def psi(o, a, J, r):
    """Psi(a, J, r) for any row form a (rows < 0 read 0), 0 <= r < n, J >= 0."""
    if lt(o, a, L(0)): return False
    if ge(o, a, mul(n_, 2)) and ge(o, a, addc(mul(n_, 2), 2)):
        raise AssertionError("read below row 2n+1")
    if lt(o, a, addc(n_, 1)): return top(o, a, a, J, r)                       # 0 <= a <= n
    if eq(o, a, addc(n_, 1)):                                                  # the sparse row n+1
        if eq(o, J, L(0)): return False
        if ge(o, N_, J):
            if eq(o, r, sub(mul(J, 2), L(1))): return True
            return eq(o, r, addc(n_, -1)) and mod3(J) == 1 and "sp1" not in MUT
        if ge(o, addc(n_, -1), J):
            mu = sub(mul(J, 2), n_)
            if ge(o, r, L(1)) and ge(o, mu, r) and mod3(sub(r, mu)) == 0: return True
            lo4 = 4 if "sp4" not in MUT else 3
            return ge(o, r, addc(n_, -2)) and ge(o, r, addc(mu, lo4)) and mod3(sub(sub(r, mu), L(1))) == 0
        return Fval(o, addc(n_, 1), J, r)
    a1 = sub(a, h_)                                                            # BOT: a = h + a1, 0 <= a1 <= n-1
    if "notrack" not in MUT:
        if eq(o, J, sub(a, addc(N_, 4))):
            return comb(o, L(-2), r) and not eq(o, r, addc(n_, -3))
        if eq(o, J, sub(a, addc(N_, 3))): return comb(o, L(-3), r)
    v = top(o, a1, a1, J, r)
    if "no2" not in MUT and eq(o, a, addc(n_, 2)) and mod3(J) == 1 and ge(o, J, L(1)) and ge(o, sub(N_, L(4)), J) \
            and eq(o, r, addc(n_, -2)):
        return False
    return v
S1 = [L(1), L(2), n_, addc(n_, 1)]
def cellval(o, a, J, r):
    """value of the cell at row a, position d = nJ + r with r any form (normalised here), J + carry >= 0 assumed."""
    r2, k = normmod(o, r, n_); J2 = addc(J, -k)
    if eq(o, r2, L(0)): return False
    return psi(o, a, J2, r2)
def rule(a, J, r):
    def prop(o):
        me = psi(o, a, J, r)
        live = False
        for s in S1:
            # (a, d - s), or the reflection (a + d - s, s - d) when d < s (then J = 0 and d = r)
            if eq(o, J, L(0)) and lt(o, r, s):
                if "norefl" not in MUT and cellval(o, sub(add(a, r), s), L(0), sub(s, r)): live = True
            elif cellval(o, a, J, sub(r, s)): live = True
            if cellval(o, sub(a, s), J, add(r, s)): live = True
        want = ge(o, r, L(1)) and not live
        return me == want
    return prop
CLASSES = ("TOP", "RN", "RS", "BOT")
def base_case(cls, al, be, rho):
    J = L(be, Q=3); r = L(rho, R=3)
    cons = [L(-1, M=1), J, r, sub(addc(n_, -1), r)]
    if cls == "TOP": a = L(al, A=3); cons += [a, sub(addc(n_, -1), a)]; Fs = addc(a, 1)
    elif cls == "RN": a = n_; Fs = addc(n_, -1); cons += [L(A=1), L(A=-1)]
    elif cls == "RS": a = addc(n_, 1); Fs = n_; cons += [L(A=1), L(A=-1)]
    else:
        a1 = L(al, A=3); a = add(h_, a1); cons += [a1, sub(addc(n_, -1), a1)]; Fs = sub(a, addc(N_, 2))
    Z = a if cls == "BOT" else addc(Fs, 1)
    cons += [sub(Z, J)]                                    # J <= Z(a)
    return (a, J, r), cons
def cases():
    for cls in CLASSES:
        for al in (range(3) if cls in ("TOP", "BOT") else [0]):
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
    """concrete zone points: (cls, al, be, rho, M, A, Q, R, a, J, r)."""
    N = (n - 1) // 2; h = n + 2; M = (n - 5) // 6
    for a in range(2 * n + 2):
        if a <= n - 1: cls, x = "TOP", a; Fs = a + 1
        elif a == n: cls, x = "RN", 0; Fs = n - 1
        elif a == n + 1: cls, x = "RS", 0; Fs = n
        else: cls, x = "BOT", a - h; Fs = a - N - 2
        for J in range((a if cls == "BOT" else Fs + 1) + 1):
            for r in range(n):
                yield cls, x % 3, J % 3, r % 3, (M, x // 3, J // 3, r // 3), a, J, r
def sanity(nmax):
    import psi235, corner235 as C
    for n in range(11, nmax + 1, 6):
        N = (n - 1) // 2; p = n * N
        X = C.xcells(n, 2 * n + 2, max(4 * p + 3 * n, n * (2 * n + 3)))
        cells = bad = badr = badx = 0; cache = {}
        for cls, al, be, rho, pt, a, J, r in zone(n):
            base, cons = base_case(cls, al, be, rho); o = Conc(pt); assert all(o.ge(c) for c in cons)
            if (a, J) not in cache: cache[(a, J)] = psi235.psi(n, a, J)
            v = psi(o, *base); cells += 1
            bad += v != bool(cache[(a, J)][r]); badx += v != bool(X[a, n * J + r]); badr += not rule(*base)(o)
        print("sanity n %d zone cells %d | evaluator != psi235.psi %d | evaluator != true X %d | rule failures %d"
              % (n, cells, bad, badx, badr), flush=True)
if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "all":
        ok, nc, lv, ce, t = run_all()
        print("Theorem P:", "ALL OK" if ok else "SOME FAIL", "| cases", nc, "| leaves", lv, "infeasibility certificates", ce, "| %.1fs" % t)
    elif mode == "sanity": sanity(int(sys.argv[2]))
    elif mode == "mutate":
        for mu in ("Gc", "sp1", "sp4", "notrack", "no2", "norefl"):
            MUT.clear(); MUT.add(mu); diff = fail = 0
            for n in (11, 17):
                for cls, al, be, rho, pt, a, J, r in zone(n):
                    base, cons = base_case(cls, al, be, rho); o = Conc(pt)
                    v1 = psi(o, *base); f1 = not rule(*base)(o)
                    MUT.discard(mu); v0 = psi(o, *base); MUT.add(mu)
                    diff += v0 != v1; fail += f1
            try: ok = run_all(quiet=True)[0]
            except AssertionError as e: ok = False
            print("mutation %-8s changes %4d zone cells, concrete rule failures %4d (n = 11, 17) -> %s"
                  % (mu, diff, fail, "ACCEPTED" if ok else "rejected"), flush=True)
