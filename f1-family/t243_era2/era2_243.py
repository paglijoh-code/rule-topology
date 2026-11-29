"""era2_243.py MODE : Theorem E2 (the era-2 closed form Psi2_s of psi243.py solves the TRUE table rule on every row
a = P h + i of the periods P = N-1+s, 0 <= s <= N, i.e. P = N-1 .. 2N-1, and the link: T240's Psi_{N+1} solves the rule on
period 2N below Psi2_N, which is T240's hypothesis (B0)) for EVERY n = 6M+5, M >= 1, with T44's exact prover lp44.
Johnny Paglino, 2026-11-28.  Track T243.

Unknowns (M, A, Q, R, T) as in base241: n = 6M+5; i = 6A + alpha; J = 3Q + beta; r = 6R + rho; s = 3T + sigma.
Rows are pairs (s, i): a read of row i - k < 0 is (s - 1, i - k + h).  Period s = -1 is T241's Psi_{N-2} (base241.psiP,
Theorem E1); period s = N+1 is T240's Psi_{N+1} (eraU240.psi, b = N+1).  Every residue mod 3 (mod 2) used is that of a
form whose unknown coefficients are multiples of 3 (of 2): asserted by lp44.mod3 / base241.mod2.
Zone 0 <= J <= 5N+5.  Lemma R (mode right): every form used (s = -1 .. N+1) equals F on 4N+3 <= J <= 5N+6, every row
(a bounded range: lp44 cannot case-split F's reduction of J mod N on an unbounded J).  Mode front: Psi2_s = F on
4N+1 <= J <= 4N+2, 0 <= s <= N (gives (F0) with T242's front lemma).  RESULT.md section 3 extends the rule to J > 5N+5 by
hand: there every cell and read is F, and F has period N in J, so each such cell repeats a zone cell of 4N+5 <= J <= 5N+4.
Families: G (1 <= s <= N-1, 324 cases), Z (s = 0, 108), E (s = N, 108), K (s = N+1: the (B0) link, 108).
 era2_243.py G K/S      : family G, slice K of S of its case list (likewise Z, E, K with an optional slice)
 era2_243.py right      : Lemma R
 era2_243.py front      : the column lemma for (F0)
 era2_243.py sanity NLIST : symbolic evaluator (concrete points) == psi243.psi2 == true X, and the rule, on the zone
 era2_243.py mutate LIST  : wrong closed forms must be rejected (default: all of MUTANTS; each mutant is run on the family
                          MUTANTS names, stopping at the first failing case; concrete counts on the n = 11 zone)"""
import sys, os, time
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H)
for p in ("../t241_period", "../t240_shift", "../t44_F1table"): sys.path.insert(0, os.path.join(H, p))
import lp44, base241 as B, eraA240 as EA, eraU240 as EU
from lp44 import add, sub, mul, addc, mod3, Conc
from base241 import L, n_, N_, h_, ge, lt, eq, mod2, half, comb, Fval
NV = 5
MUT = set()
def oddl(o, k): return EA.oddl(o, k)
def Wc(o, m, r): return EU.Wc(o, m, r)
def combw(o, m, r):
    """comb with the label taken mod h into [-3, ...): C(m + h) for m < -3 (C(m) = C(m + h) for -3 <= m <= -1)."""
    if "wrap" not in MUT:
        while o.ge(sub(L(-4), m)): m = add(m, h_)
    return comb(o, m, r)
def left1(o, P, i, J, r):
    """psiP241's Psi_P without its track (base241.psiP's rows 0..n+1 branch), labels of bar and triangle wrapped mod h."""
    if ge(o, n_, i):
        v = None; g0 = B.Gof(o, i)
        x6 = sub(addc(n_, -4), i)
        if all(c % 6 == 0 for c in x6[1:]) and x6[0] % 6 == 0:
            j = tuple(c // 6 for c in x6)
            if ge(o, j, L(0)) and ge(o, P, addc(mul(j, 3), 2)):
                if ge(o, sub(addc(N_, -4), mul(j, 3)), J): v = comb(o, add(addc(g0, 3), mul(J, 2)), r); g0 = addc(g0, 3)
                elif eq(o, J, sub(addc(N_, -3), mul(j, 3))): v = comb(o, L(-1), r); g0 = addc(g0, 3)
        x = sub(addc(n_, -6), mul(sub(i, sub(addc(n_, 1), P)), 2))
        b0 = sub(addc(N_, 2), P)
        if ge(o, i, sub(addc(n_, 1), P)) and ge(o, J, b0) and ge(o, sub(addc(n_, -3), P), J) and \
                o.ge(sub(add(g0, mul(J, 2)), addc(x, 3))):
            v = combw(o, addc(x, (1, 0, 2)[mod3(sub(J, b0))]), r)
        if ge(o, J, sub(addc(n_, -2), P)) and ge(o, addc(n_, -4), J) and ge(o, i, addc(J, 4)):
            v = combw(o, add(mul(sub(J, i), 2), addc(n_, 2)), r)
        if v is None: v = B.top(o, i, J, r)
        return v
    return B.sparse(o, J, r) or B.added1(o, P, J, r)
def psi2a(o, s, i, J, r):
    P = add(addc(N_, -1), s); b = sub(addc(mul(N_, 2), 2), s); T = sub(addc(mul(N_, 2), 1), s); tau = sub(L(-3), s)
    t = sub(J, i); sN = eq(o, s, N_)
    if ge(o, t, L(-1)):
        if lt(o, i, n_):
            if ge(o, addc(N_, -2), t):
                if lt(o, i, b) and "lastbar" not in MUT: return comb(o, mul(t, 2), r)
                return comb(o, oddl(o, addc(t, 2)), r)
            if eq(o, t, addc(N_, -1)): return comb(o, L(-2), r)
            if eq(o, t, N_): return comb(o, L(-3), r)
            if lt(o, t, T): return Fval(o, i, J, r)
            if eq(o, t, T): return Wc(o, sub(addc(n_, -2 if "uplab" not in MUT else 1), mul(s, 2)), r)
            if ge(o, addc(mul(N_, 2), -2), t): return comb(o, mul(sub(t, N_), 2), r)
            if eq(o, t, addc(mul(N_, 2), -1)): return comb(o, L(-2), r)
            if eq(o, t, mul(N_, 2)): return comb(o, L(-3), r)
            return Fval(o, i, J, r)
        if sN and eq(o, i, n_) and ge(o, t, addc(N_, -1)) and ge(o, addc(mul(N_, 2), -2), t) and "rowN" not in MUT:
            return comb(o, mul(sub(t, N_), 2), r)
        if ge(o, addc(mul(N_, 2) if sN else N_, -2), t): return comb(o, oddl(o, addc(t, 2)), r)
        return Fval(o, i, J, r)
    if sN and ge(o, i, L(5)) and ge(o, t, sub(L(-2), N_)) and ge(o, L(-2), t) and "ext" not in MUT:
        return comb(o, oddl(o, addc(t, 2)), r)
    if eq(o, t, L(-2)): return comb(o, L(-1), r)
    if ge(o, i, addc(N_, 2)) and eq(o, t, tau):
        return comb(o, L(-3), r) if sN else Wc(o, sub(addc(n_, -4), mul(s, 2)), r)
    if eq(o, t, L(-3)) and ge(o, i, L(5)): return comb(o, L(-3), r)
    if eq(o, t, L(-4)) and ge(o, i, L(5)): return comb(o, L(-2), r)
    if ge(o, L(-5), t) and lt(o, tau, t) and ge(o, J, sub(addc(n_, -4), P)):
        return comb(o, mul(addc(add(t, N_), 3), 2), r)
    return left1(o, P, i, J, r)
def psi2(o, s, i, J, r):
    """Psi2_s(i, J, r): row a = (N-1+s) h + i, 0 <= s <= N, 0 <= i <= n+1, block J >= 0, residue 0 <= r < n."""
    P = add(addc(N_, -1), s)
    if eq(o, s, L(0)):
        if eq(o, i, addc(n_, 1)) and ge(o, sub(J, i), L(-1)) and "s0row" not in MUT: return psi2a(o, s, i, J, r)
        return B.psiP(o, P, i, J, r)
    v = psi2a(o, s, i, J, r)
    if eq(o, i, L(0)) and "row0" not in MUT:
        x = sub(n_, r)
        if mod2(x) == 0:
            k = half(x)
            if ge(o, k, L(1)) and ge(o, k, addc(s, -1)) and mod3(addc(add(J, k), -2)) == 0 and \
                    ge(o, addc(N_, 1), add(J, k)) and (ge(o, k, L(2)) or ge(o, addc(N_, -4), J)):
                v = False
    if eq(o, i, addc(n_, 1)) and ge(o, addc(N_, -2), J) and "rowS" not in MUT:
        c3 = sub(addc(n_, -3), P)
        m = J if ge(o, J, c3) else c3
        st = addc(mul(m, 2), 6)
        if ge(o, addc(st, -4), r) or (eq(o, r, addc(st, -2)) and lt(o, J, c3) and mod3(add(J, P)) == 0):
            v = v and ge(o, r, L(1))
        else:
            v = ge(o, r, st) and mod3(add(r, J)) == 0
    return v
def form(o, s, i, J, r):
    if eq(o, s, L(-1)): return B.psiP(o, addc(N_, -2), i, J, r)
    if eq(o, s, addc(N_, 1)): return EU.psi(o, i, J, r, addc(N_, 1))
    return psi2(o, s, i, J, r)
def cellval(o, s, i, J, r):
    if lt(o, i, L(0)): s = addc(s, -1); i = add(i, h_)
    r2, k = B.normmod(o, r, n_); J2 = addc(J, -k)
    if eq(o, r2, L(0)): return False
    return form(o, s, i, J2, r2)
def rule(s, i, J, r):
    S1 = [L(1), L(2), n_, addc(n_, 1)]
    def prop(o):
        me = form(o, s, i, J, r); live = False
        for k in S1:
            if eq(o, J, L(0)) and lt(o, r, k):
                if cellval(o, s, sub(add(i, r), k), L(0), sub(k, r)): live = True
            elif cellval(o, s, i, J, sub(r, k)): live = True
            if cellval(o, s, sub(i, k), J, add(r, k)): live = True
        return me == (ge(o, r, L(1)) and not live)
    return prop
FAM = {"Z": L(0), "E": N_, "K": addc(N_, 1)}
def base_case(fam, al, be, rho, sg):
    i = L(al, A=6); J = L(be, Q=3); r = L(rho, R=6)
    cons = [L(-1, M=1), i, sub(addc(n_, 1), i), J, sub(addc(mul(N_, 5), 5), J), r, sub(addc(n_, -1), r)]
    if fam == "G": s = L(sg, T=3); cons += [addc(s, -1), sub(addc(N_, -1), s)]
    else: s = FAM[fam]; cons += [L(T=1), L(T=-1)]
    return (s, i, J, r), cons
def cases(fam):
    for al in range(6):
        for be in range(3):
            for rho in range(6):
                for sg in (range(3) if fam == "G" else [0]): yield al, be, rho, sg
def run_fam(fam, sl=None, quiet=False):
    ok = True; leaves = certs = nc = 0; tot = 0.0; cl = list(cases(fam))
    if sl: K, S = sl; cl = cl[K::S]
    for c in cl:
        base, cons = base_case(fam, *c)
        res, fails, dt = lp44.prove(rule(*base), cons, NV)
        nc += 1; ok &= res in ("OK", "empty"); leaves += lp44.STAT["leaves"]; certs += lp44.STAT["cert"]; tot += dt
        if not quiet or res not in ("OK", "empty"):
            print("%s case alpha %d beta %d rho %d sigma %d: %s leaves %d certs %d %.1fs" % ((fam,) + c + (res,
                  lp44.STAT["leaves"], lp44.STAT["cert"], dt)), flush=True)
            for cs, wit in fails[:2]: print("   failing witness (M,A,Q,R,T) =", tuple(str(v) for v in wit), flush=True)
        if quiet and not ok: break
    return ok, nc, leaves, certs, tot
def right(lo=4, hi=(5, 6), slo=-1, shi=1, name="Lemma R (all forms = F on 4N+3 <= J <= 5N+6)", c=3):
    """form(s, i, J, r) == F for lo N + c <= J <= hi[0] N + hi[1], slo <= s <= N + shi, 0 <= i <= n+1, 0 <= r < n."""
    ok = True; lv = ce = nc = 0; tot = 0.0
    for al in range(6):
        for be in range(3):
            for rho in range(6):
                for sg in range(3):
                    i = L(al, A=6); J = L(be, Q=3); r = L(rho, R=6); s = L(sg, T=3)
                    cons = [L(-1, M=1), i, sub(addc(n_, 1), i), sub(J, addc(mul(N_, lo), c)),
                            sub(addc(mul(N_, hi[0]), hi[1]), J), r, sub(addc(n_, -1), r), addc(s, -slo), sub(addc(N_, shi), s)]
                    prop = lambda o, s=s, i=i, J=J, r=r: form(o, s, i, J, r) == Fval(o, i, J, r)
                    res, fails, dt = lp44.prove(prop, cons, NV); tot += dt; ok &= res in ("OK", "empty"); nc += 1
                    lv += lp44.STAT["leaves"]; ce += lp44.STAT["cert"]
                    if res not in ("OK", "empty"):
                        print("case", al, be, rho, sg, res, [tuple(map(str, w)) for _, w in fails[:2]], flush=True)
    print(name + ":", "ALL OK" if ok else "SOME FAIL", "| cases", nc, "| leaves", lv, "certificates", ce,
          "| %.1fs" % tot, flush=True)
    return ok
def zone(n, fam, Jmax=None):
    M = (n - 5) // 6; N = (n - 1) // 2
    ss = {"G": range(1, N), "Z": [0], "E": [N], "K": [N + 1]}[fam]
    for s in ss:
        for i in range(n + 2):
            for J in range(Jmax if Jmax is not None else 5 * N + 6):
                for r in range(n):
                    yield (i % 6, J % 3, r % 6, s % 3 if fam == "G" else 0), (M, i // 6, J // 3, r // 6, s // 3 if fam == "G" else 0), s, i, J, r
def sanity(nlist):
    import psi243 as Z, corner235 as C, psiA240 as PA
    for n in nlist:
        N = (n - 1) // 2; h = n + 2
        X = C.xcells(n, (2 * N + 1) * h, n * (5 * N + 6))
        for fam in ("Z", "G", "E", "K"):
            cells = bad = badx = badr = 0; cache = {}
            for c, pt, s, i, J, r in zone(n, fam):
                base, cons = base_case(fam, *c); o = Conc(pt); assert all(o.ge(x) for x in cons)
                P = N - 1 + s
                if (s, i, J) not in cache:
                    cache[(s, i, J)] = Z.psi2(n, P, i, J) if fam != "K" else X[P * h + i, n * J:n * J + n]
                v = form(o, *base); cells += 1
                bad += v != bool(cache[(s, i, J)][r]); badx += v != bool(X[P * h + i, n * J + r]); badr += not rule(*base)(o)
            print("sanity n %d family %s zone cells %d | evaluator != psi243 %d | evaluator != true X %d | rule failures %d"
                  % (n, fam, cells, bad, badx, badr), flush=True)
MUTANTS = {"wrap": "G", "lastbar": "G", "uplab": "G", "rowN": "E", "ext": "E", "s0row": "Z", "row0": "G", "rowS": "G"}
if __name__ == "__main__":
    mode = sys.argv[1]
    if mode in ("G", "Z", "E", "K"):
        sl = tuple(map(int, sys.argv[2].split("/"))) if len(sys.argv) > 2 else None
        ok, nc, lv, ce, t = run_fam(mode, sl)
        print("Theorem E2 family %s%s:" % (mode, "" if not sl else " slice %d/%d" % sl), "ALL OK" if ok else "SOME FAIL",
              "| cases", nc, "| leaves", lv, "infeasibility certificates", ce, "| %.1fs" % t, flush=True)
    elif mode == "right": right()
    elif mode == "front": right(4, (4, 2), 0, 0, "Column lemma (Psi2_s = F on 4N+1 <= J <= 4N+2, 0 <= s <= N)", 1)
    elif mode == "sanity": sanity(list(map(int, sys.argv[2].split(","))))
    elif mode == "mutate":
        for mu in (sys.argv[2].split(",") if len(sys.argv) > 2 else MUTANTS):
            MUT.clear(); MUT.add(mu); diff = fail = 0
            for n in (11,):
                for fam in ("Z", "G", "E"):
                    for c, pt, s, i, J, r in zone(n, fam):
                        base, cons = base_case(fam, *c); o = Conc(pt)
                        v1 = form(o, *base); f1 = not rule(*base)(o)
                        MUT.discard(mu); v0 = form(o, *base); MUT.add(mu)
                        diff += v0 != v1; fail += f1
            t0 = time.process_time(); ok = True
            try:
                for fam in MUTANTS[mu]:
                    ok = run_fam(fam, quiet=True)[0]
                    if not ok: break
            except AssertionError: ok = False
            print("mutation %-7s changes %5d zone cells, concrete rule failures %5d (n = 11) -> family %s %s (%.1fs)"
                  % (mu, diff, fail, MUTANTS[mu], "ACCEPTED" if ok else "rejected", time.process_time() - t0), flush=True)
