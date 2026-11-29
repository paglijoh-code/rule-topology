"""end242.py MODE : the end of the k = 1 band of the F1 true table (items 2, 3 of T240 section 5), for EVERY n = 6M+5, M >= 1,
with T44's exact prover lp44.  Johnny Paglino, 2026-11-28.  Track T242.

Relative coordinates as in T240: a = hP + i, 0 <= i <= n+1, t = J - i, b = 3N + 1 - P (a free linear unknown, b = 3B + gamma).
Y = T230's reference field (base230.ycode), here in relative coordinates (hand reduction in RESULT.md section 1; `sanity`
checks it cell by cell against corner235.ylab):
   k = 1 iff  b >= 5, or b = 4 and t >= -(N+4), or b = 3 and t >= N-1, or b = 2 and t >= 3N+2;   else k = 2  (b >= -2N)
   cut_1 = N + 1 + i - 2[i >= n], cut_2 = cut_1 + N
   Gamma_1 = Phi_1 if J < cut_1 else F
   Gamma_2 = Phi_2 if J < cut_2 else F                              when new := b <= -(N-2) or (b = -(N-3) and (t <= N-1 or i >= n))
           = Phi_1 if J < (cut_2 if i < n else cut_1) else F        otherwise
   Phi_1 = lib228.phicode at a_f(1): s = (N-2-t) mod h, q = 3 - b + floor((N-2-t)/h)
   Phi_2 = lib228.phicode at a_f(2): s = (-t-5) mod h,  q = 4 - b - 4N + floor((-t-5)/h)
Family: Omega_b = Psi_b of T240 (eraU240.psi) for b >= -(N-3);
        Omega_{-(N-2)} (period 4N-1) = Y except on rows i <= n-2: C(-3) at t = N and W(-1) at t = N+1 (the last 2N rows of
        the upper track of era B);   Omega_b = Y for -2N <= b <= -(N-1)  (periods 4N .. 5N+1).
 end242.py all          : transfer lemma for -2N <= b <= -(N-2), zone 0 <= J <= 4N+3: the h rows above carry Omega_{b+1}, the
                          period carries Omega_b, then every cell satisfies the true-table rule
 end242.py right        : the same for 4N+4 <= J <= 5N+3 (all reads are F there; F has period N in J)
 end242.py compare      : for -(N-3) <= b <= N+1, 0 <= J <= 5N+4: Psi_b(cell) == Y(cell), or the block lies in the H* box
                          {J <= 4N, a - J <= a_f(1) + (n+1)(N+1)}  (in relative form: b >= -(N-4) or t >= -(N+3))
 end242.py sanity NMAX  : symbolic Y == corner235.ylab on periods 2N..5N+1, J < 5N+5; Omega == true X and the rule on the
                          zone of periods 4N-1..5N+1
 end242.py mutate       : wrong forms must be rejected"""
import sys, os, time
H = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(H, "../t240_shift")); sys.path.insert(0, os.path.join(H, "../t44_F1table"))
import lp44, eraA240 as EA, eraU240 as EU
from lp44 import add, sub, mul, addc, mod3, Conc
from eraA240 import L, n_, N_, h_, ge, lt, eq, normmod, comb, Fval, S1, NV
from eraU240 import Wc
MUT = set()
def phi(o, which, b, t, J, r):
    """lib228.phicode / corner235.philab, line by line (first matching 'put' wins)."""
    if which == 1: e = sub(addc(N_, -2), t); qb = sub(L(3), b)
    else: e = sub(L(-5), t); qb = sub(sub(L(4), b), mul(N_, 4))
    s, k = normmod(o, e, h_); q = addc(qb, -k); kind = 0
    q0 = ge(o, L(0), q); n2 = mul(n_, 2); s2 = mul(s, 2)
    if ge(o, addc(N_, -1), s):
        if ge(o, sub(add(add(J, s), q), N_), L(0)): m = addc(sub(n_, s2), -2) if ge(o, s, L(1)) else L(-1)
        else: m = addc(sub(n_, s2), -5)
    elif eq(o, s, N_): m = L(-1)
    elif q0 and ge(o, mul(N_, 2), s): m = addc(sub(n2, s2), -3 if "philab" not in MUT else -6)
    elif q0 and eq(o, s, addc(mul(N_, 2), 1)): m = L(-3)
    elif q0: m = L(-2)
    elif eq(o, s, addc(N_, 1)): m = L(-3)
    elif eq(o, s, addc(mul(N_, 2), 2)): m = L(-2)
    elif ge(o, q, N_) and eq(o, s, addc(N_, 2)): m = L(-2)
    elif ge(o, q, N_): m = sub(n2, s2)
    else:
        x = addc(add(N_, q), 1)
        if eq(o, s, addc(N_, 2)): m = L(-2); kind = 2 if eq(o, q, L(1)) else 0
        elif lt(o, s, x): m = sub(n2, s2)
        elif eq(o, s, x): m = addc(sub(n2, s2), -3); kind = 1
        elif ge(o, mul(N_, 2), s): m = addc(sub(n2, s2), -3)
        else: m = L(-3)
    v = comb(o, m, r)
    if kind == 1 and eq(o, r, addc(m, 4)): return False
    if kind == 2 and eq(o, r, addc(n_, -3)): return False
    return v
def Y(o, i, J, r, b):
    """T230's Y at relative row 0 <= i <= n+1 of the period with parameter b, -2N <= b <= N+1, block 0 <= J <= 5N+4."""
    t = sub(J, i); big = ge(o, i, n_)
    c1 = addc(add(N_, i), -1 if big else 1); c2 = add(c1, N_ if "cut2" not in MUT else addc(N_, 1))
    k1 = ge(o, b, L(5)) or (eq(o, b, L(4)) and ge(o, t, sub(L(-4), N_))) or (eq(o, b, L(3)) and ge(o, t, addc(N_, -1))) \
        or (eq(o, b, L(2)) and ge(o, t, addc(mul(N_, 3), 2)))
    if k1: return phi(o, 1, b, t, J, r) if lt(o, J, c1) else Fval(o, i, J, r)
    new = ge(o, sub(L(2), N_), b) or (eq(o, b, sub(L(3), N_)) and (ge(o, addc(N_, -1), t) or big))
    if new: return phi(o, 2, b, t, J, r) if lt(o, J, c2) else Fval(o, i, J, r)
    return phi(o, 1, b, t, J, r) if lt(o, J, c1 if big else c2) else Fval(o, i, J, r)
def fam(o, i, J, r, b):
    if lt(o, i, L(0)): i = add(i, h_); b = addc(b, 1)
    if ge(o, b, sub(L(3), N_)): return EU.psi(o, i, J, r, b)
    if eq(o, b, sub(L(2), N_)) and ge(o, addc(n_, -2 if "rows" not in MUT else -1), i) and "notrack" not in MUT:
        t = sub(J, i)
        if eq(o, t, N_) and "nonb" not in MUT: return comb(o, L(-3), r)
        if eq(o, t, addc(N_, 1)): return Wc(o, L(-1 if "wlab" not in MUT else 2), r)
    if "late" in MUT and eq(o, b, sub(L(1), N_)) and eq(o, sub(J, i), addc(N_, 2)) and ge(o, addc(n_, -2), i): return Wc(o, L(-3), r)
    return Y(o, i, J, r, b)
def cellval(o, i, J, r, b):
    r2, k = normmod(o, r, n_); J2 = addc(J, -k)
    if eq(o, r2, L(0)): return False
    return fam(o, i, J2, r2, b)
def rule(i, J, r, b):
    def prop(o):
        me = fam(o, i, J, r, b); live = False
        for s in S1:
            if eq(o, J, L(0)) and lt(o, r, s):
                if "norefl" not in MUT and cellval(o, sub(add(i, r), s), L(0), sub(s, r), b): live = True
            elif cellval(o, i, J, sub(r, s), b): live = True
            if cellval(o, sub(i, s), J, add(r, s), b): live = True
        return me == (ge(o, r, L(1)) and not live)
    return prop
def inbox(o, i, J, b):
    """block in the H* box {J <= 4N, a - J <= a_f(1) + (n+1)(N+1)}: the second condition is t >= N - h(N-2+b)."""
    if not ge(o, mul(N_, 4) if "jb" not in MUT else addc(mul(N_, 4), -1), J): return False
    if ge(o, b, sub(L(4), N_)): return True
    t = sub(J, i)
    if eq(o, b, sub(L(3), N_)): return ge(o, t, sub(L(-3 if "ab" not in MUT else -2), N_))
    if eq(o, b, sub(L(2), N_)): return ge(o, t, N_)
    return False
def cmp(i, J, r, b):
    def prop(o): return EU.psi(o, i, J, r, b) == Y(o, i, J, r, b) or inbox(o, i, J, b)
    return prop
MODE = ["zone"]
def base_case(cls, al, be, rho, ga):
    J = L(be, Q=3); r = L(rho, R=3); b = L(ga, B=3)
    if MODE[0] == "right": Jlo, Jhi = addc(mul(N_, 4), 4), addc(mul(N_, 5), 3)
    elif MODE[0] == "compare": Jlo, Jhi = L(0), addc(mul(N_, 5), 4)
    else: Jlo, Jhi = L(0), addc(mul(N_, 4), 3)
    if MODE[0] == "compare": blo, bhi = sub(L(3), N_), addc(N_, 1)
    else: blo, bhi = mul(N_, -2), sub(L(2), N_)
    cons = [L(-1, M=1), sub(J, Jlo), sub(Jhi, J), r, sub(addc(n_, -1), r), sub(b, blo), sub(bhi, b)]
    if cls == "REG": i = L(al, A=3); cons += [i, sub(addc(n_, -1), i)]
    elif cls == "RN": i = n_; cons += [L(A=1), L(A=-1)]
    else: i = addc(n_, 1); cons += [L(A=1), L(A=-1)]
    return (i, J, r, b), cons
cases = EU.cases
def run_all(quiet=False, only=None):
    ok = True; leaves = certs = nc = 0; tot = 0.0; f = cmp if MODE[0] == "compare" else rule
    for k, (cls, al, be, rho, ga) in enumerate(cases()):
        if only is not None and k % only[1] != only[0]: continue
        base, cons = base_case(cls, al, be, rho, ga)
        res, fails, dt = lp44.prove(f(*base), cons, NV, 0)
        nc += 1; ok &= res == "OK"; leaves += lp44.STAT["leaves"]; certs += lp44.STAT["cert"]; tot += dt
        if not quiet or res != "OK":
            print("case %-3s alpha %d beta %d rho %d gamma %d: %s leaves %d certs %d %.1fs" % (cls, al, be, rho, ga, res,
                  lp44.STAT["leaves"], lp44.STAT["cert"], dt), flush=True)
            for cs, wit in fails[:2]: print("   failing witness (M,A,Q,R,B) =", tuple(str(v) for v in wit), flush=True)
        if quiet and not ok: break
    return ok, nc, leaves, certs, tot
def zone(n, blo, bhi, Jhi):
    M = (n - 5) // 6
    for b in range(blo, bhi + 1):
        for i in range(n + 2):
            cls, x = ("REG", i) if i <= n - 1 else (("RN", 0) if i == n else ("RS", 0))
            for J in range(Jhi + 1):
                for r in range(n):
                    yield cls, x % 3, J % 3, r % 3, b % 3, (M, x // 3, J // 3, r // 3, b // 3), b, i, J, r
def sanity(nmax):
    sys.path.insert(0, os.path.join(H, "../t240_shift")); import numpy as np, lib240 as Q
    C = Q.C
    for n in range(11, nmax + 1, 6):
        N = (n - 1) // 2; h = n + 2; t0 = time.process_time(); J1 = 5 * N + 5; A1 = h * (5 * N + 2)
        A, Jg = C.grids(A1, J1); m, kd, K = C.ylab(n, A, Jg); Yc = C.cells_of(n, m, kd); cells = bad = 0
        MODE[0] = "compare"
        for cls, al, be, rho, ga, pt, b, i, J, r in zone(n, -2 * N, N + 1, 5 * N + 4):
            base, cons = base_case(cls, al, be, rho, ga); o = Conc(pt)
            cells += 1; bad += Y(o, *base) != bool(Yc[h * (3 * N + 1 - b) + i, J, r])
        print("sanity n %d: symbolic Y != corner235.ylab on %d of %d cells (periods %d..%d, J < %d) | k values there %s"
              % (n, bad, cells, 2 * N, 5 * N + 1, J1, sorted(set(K[2 * N * h:].ravel().tolist()))), flush=True)
        X = C.xcells(n, A1, n * (4 * N + 6)); cells = badx = badr = 0; MODE[0] = "zone"
        for cls, al, be, rho, ga, pt, b, i, J, r in zone(n, -2 * N, -(N - 2), 4 * N + 3):
            base, cons = base_case(cls, al, be, rho, ga); o = Conc(pt); assert all(o.ge(c) for c in cons)
            v = fam(o, *base); cells += 1; badx += v != bool(X[h * (3 * N + 1 - b) + i, n * J + r]); badr += not rule(*base)(o)
        print("sanity n %d periods %d..%d (b = %d..%d), zone cells %d | Omega != true X %d | rule failures %d | cpu %.0fs"
              % (n, 4 * N - 1, 5 * N + 1, -(N - 2), -2 * N, cells, badx, badr, time.process_time() - t0), flush=True)
if __name__ == "__main__":
    mode = sys.argv[1]
    if mode in ("all", "right", "compare"):
        MODE[0] = {"all": "zone"}.get(mode, mode)
        only = (int(sys.argv[2]), int(sys.argv[3])) if len(sys.argv) > 3 else None
        ok, nc, lv, ce, t = run_all(quiet=mode != "all" and only is None, only=only)
        name = {"all": "Tail transfer, zone 0 <= J <= 4N+3, -2N <= b <= -(N-2)", "right": "Tail transfer right of the zone, 4N+4 <= J <= 5N+3",
                "compare": "Psi_b == Y outside the H* box, -(N-3) <= b <= N+1, 0 <= J <= 5N+4"}[mode]
        print(name + ("" if only is None else " slice %d of %d" % only) + ":", "ALL OK" if ok else "SOME FAIL", "| cases", nc,
              "| leaves", lv, "infeasibility certificates", ce, "| %.1fs" % t)
    elif mode == "sanity": sanity(int(sys.argv[2]))
    elif mode == "mutate":
        for mu in sys.argv[2].split(",") if len(sys.argv) > 2 else ("notrack", "nonb", "wlab", "rows", "late", "cut2", "philab", "norefl", "jb", "ab"):
            MUT.clear(); MODE[0] = "compare" if mu in ("jb", "ab") else "zone"; diff = fail = 0; n = 11; N = 5
            zz = zone(n, -(N - 3), N + 1, 5 * N + 4) if MODE[0] == "compare" else zone(n, -2 * N, -(N - 2), 4 * N + 3)
            for cls, al, be, rho, ga, pt, b, i, J, r in zz:
                base, cons = base_case(cls, al, be, rho, ga); o = Conc(pt)
                if MODE[0] == "compare":
                    v0 = inbox(o, base[0], base[1], base[3]); MUT.add(mu); v1 = inbox(o, base[0], base[1], base[3]); f1 = not cmp(*base)(o)
                else: v0 = fam(o, *base); MUT.add(mu); v1 = fam(o, *base); f1 = not rule(*base)(o)
                MUT.discard(mu); diff += v0 != v1; fail += f1
            MUT.add(mu); t0 = time.process_time()
            try: ok = run_all(quiet=True)[0]
            except AssertionError as e: ok = False
            print("mutation %-7s (%s) changes %5d cells, concrete failures %5d (n = 11) -> %s | %.0fs"
                  % (mu, MODE[0], diff, fail, "ACCEPTED" if ok else "rejected", time.process_time() - t0), flush=True)
        MUT.clear()
