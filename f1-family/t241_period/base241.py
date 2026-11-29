"""base241.py MODE : Theorem E1 (psiP241's closed form Psi_P solves the TRUE table rule on every row a = P h + i of era 1,
3 <= P <= N-2, 0 <= i <= n+1, with the reflection at d = 0) for EVERY n = 6M+5, M >= 1, with T44's exact prover lp44,
the map period P being an UNKNOWN.  Johnny Paglino, 2026-11-28.  Track T241.

Unknowns (M, A, Q, R, T):  n = 6M+5;  row-in-period i = 6A + alpha (0 <= alpha <= 5);  block J = 3Q + beta;
residue r = 6R + rho (0 <= rho <= 5);  period P = 3T + pi.  Rows are pairs (P, i), never the product P h: a read of row
a - s is (P, i - s), or (P - 1, i - s + h) when i - s < 0; so every atom is linear in the unknowns.
Residues mod 6 of i and r are needed: the copy rows are i = n - 4 - 6j (j = (n-4-i)/6), and the cumulative cells of rows
0 and n+1 are r = n - 2k, n - 1 - 2k, n - 2 - 2k with k = (n - r - c)/2 and a mod-3 condition on J + k.  Every residue
mod 3 (mod 2) used is that of a form whose unknown coefficients are multiples of 3 (of 2): asserted.
Zone 0 <= J <= n + N + 2.  Right of it every read is an F block (every row of periods P, P-1 has Psi = F for
J >= n + N), the cell is F, every read row is >= 0, J >= 2: T44's bulk rule (RESULT.md section 2).
Cases: alpha (6) x beta (3) x rho (6) x pi (3) = 324; run in slices `all K/S` (slice K of S) to keep each run < 3 min.
 base241.py all [K/S]    : prove the rule on era 1 (P unknown), slice K of S of the case list
 base241.py lemma        : Psi_P at P = 2 equals T239's symbolic Psi3 on period 2 (rows 2h .. 2h+n+1), zone J <= 4n
 base241.py sanity NLIST : symbolic evaluator (concrete points) == psiP241.psiP == true X, and the rule, on the zone
 base241.py mutate LIST  : wrong closed forms must be rejected"""
import sys, os, time
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H)
for p in ("../t44_F1table",): sys.path.insert(0, os.path.join(H, p))
import lp44
from lp44 import add, sub, mul, addc, mod3, Conc
MUT = set()
NV = 5
def L(c=0, M=0, A=0, Q=0, R=0, T=0): return (c, M, A, Q, R, T)[:NV + 1]
def setdim(nv):
    global NV, n_, N_, h_
    NV = nv; n_ = L(5, M=6); N_ = L(2, M=3); h_ = L(7, M=6)
setdim(5)
ge = lambda o, x, y: o.ge(sub(x, y))
lt = lambda o, x, y: o.ge(sub(sub(y, x), L(1)))
def eq(o, x, y): return o.ge(sub(x, y)) and o.ge(sub(y, x))
def mod2(x):
    assert all(v % 2 == 0 for v in x[1:]), ("mod2 of a form with free parity", x); return x[0] % 2
def half(x):
    assert all(v % 2 == 0 for v in x), ("half of an odd form", x); return tuple(v // 2 for v in x)
def normmod(o, x, base, lo=0):
    k = 0
    while o.ge(sub(L(lo - 1), x)): x = add(x, base); k += 1
    while o.ge(sub(x, addc(base, lo))): x = sub(x, base); k -= 1
    return x, k
def comb(o, m, r):
    if not o.ge(addc(r, -1)): return False
    if mod3(sub(r, m)) == 0 and o.ge(sub(m, r)): return True
    return mod3(sub(sub(r, m), L(1))) == 0 and o.ge(sub(r, addc(m, 4)))
# ---- T235's rows 0..n+1 (symbolic copies of psi235.top / psi235.psi(n+1) / Fform.F), row given by i = a mod h ----
def Fval(o, i, J, r):
    if lt(o, i, n_):
        w, _ = normmod(o, sub(sub(J, i), L(1)), N_); return comb(o, addc(mul(w, 2), -1), r)
    sh = 0 if eq(o, i, n_) else -1
    w, _ = normmod(o, addc(J, sh), N_); return comb(o, addc(mul(w, 2), -2), r)
def Gof(o, i):
    if eq(o, i, n_): return L(-3)
    return addc(sub(n_, i), (-1, -2, 0)[mod3(i)])
def front(o, i): return addc(i, 1) if lt(o, i, n_) else addc(n_, -1)
def top(o, i, J, r):
    if ge(o, J, front(o, i)): return Fval(o, i, J, r)
    g = add(Gof(o, i), mul(J, 2))
    if ge(o, addc(n_, -4), g): return comb(o, g, r)
    t = sub(i, J)
    if eq(o, t, L(0)): return comb(o, L(-3), r)
    k = mod3(t)
    if k == 1: return comb(o, L(-2), r)
    if k == 2: return comb(o, L(-1), r)
    return comb(o, addc(n_, -4), r)
def sparse(o, J, r):
    if eq(o, J, L(0)): return False
    if ge(o, N_, J):
        if eq(o, r, addc(mul(J, 2), -1)): return True
        return eq(o, r, addc(n_, -1)) and mod3(J) == 1
    if ge(o, addc(n_, -1), J):
        mu = sub(mul(J, 2), n_)
        if ge(o, r, L(1)) and ge(o, mu, r) and mod3(sub(r, mu)) == 0: return True
        return ge(o, r, addc(n_, -2)) and ge(o, r, addc(mu, 4)) and mod3(sub(sub(r, mu), L(1))) == 0
    return Fval(o, addc(n_, 1), J, r)
# ---- era 1: the new features (psiP241.py docstring) ----
def removed0(o, P, J, r):
    """row 0: the cell r = n - 2k, 1 <= k <= P, J = 2 - k (mod 3), J <= N-4 (k = 1) or N+1-k (k >= 2), is removed."""
    if "row0" in MUT: return False
    x = sub(n_, r)
    if mod2(x): return False
    k = half(x)
    if not (ge(o, k, L(1)) and ge(o, P, k) and mod3(addc(add(J, k), -2)) == 0): return False
    if eq(o, k, L(1)): return ge(o, addc(N_, -4), J)
    return ge(o, sub(addc(N_, 1), k), J)
def added1(o, P, J, r):
    """row n+1: the cells n-1-2k (J = 1-k mod 3, J <= n-4-k) and n-2-2k (J = 2-k mod 3, N+3-k <= J <= n-3-k), 1 <= k <= P."""
    x = sub(addc(n_, -1), r)
    if mod2(x) == 0 and "rowA" not in MUT:
        k = half(x)
        if ge(o, k, L(1)) and ge(o, P, k) and mod3(addc(add(J, k), -1)) == 0 and ge(o, sub(addc(n_, -4), k), J): return True
    x = sub(addc(n_, -2), r)
    if mod2(x) == 0 and "rowB" not in MUT:
        k = half(x)
        lo = 3 if "rowB2" not in MUT else 6      # lo = 1 is equivalent (J+k = 2 mod 3), so the mutant uses 6
        if ge(o, k, L(1)) and ge(o, P, k) and mod3(addc(add(J, k), -2)) == 0 and ge(o, sub(addc(n_, -3), k), J) \
                and ge(o, add(J, k), addc(N_, lo)): return True
    return False
def psiP(o, P, i, J, r):
    """Psi_P(i, J, r): row a = P h + i (0 <= i <= n+1), 2 <= P <= N-2, block J >= 0, residue 0 <= r < n."""
    u = sub(J, i)
    if lt(o, i, n_) and ge(o, u, sub(N_, P)):                                         # the track
        if ge(o, u, addc(N_, 1)): return Fval(o, i, J, r)
        if eq(o, u, N_): v = comb(o, L(-3), r)
        elif eq(o, u, addc(N_, -1)): v = comb(o, L(-2), r)
        elif ge(o, u, addc(sub(N_, P), 1)): v = comb(o, mul(u, 2), r)
        elif "trackD" in MUT: v = comb(o, addc(mul(u, 2), -3), r)
        else: v = comb(o, addc(mul(u, 2), -3), r) and not eq(o, r, addc(mul(u, 2), 1))
        if eq(o, i, L(0)) and removed0(o, P, J, r): return False
        return v
    if ge(o, n_, i):                                                                   # rows 0 .. n
        v = None; g0 = Gof(o, i)
        x6 = sub(addc(n_, -4), i)                                                     # copy rows i = n - 4 - 6j
        if "copy" not in MUT and all(c % 6 == 0 for c in x6[1:]) and x6[0] % 6 == 0:
            j = tuple(c // 6 for c in x6)
            if ge(o, j, L(0)) and ge(o, P, addc(mul(j, 3), 2)):
                if ge(o, sub(addc(N_, -4), mul(j, 3)), J): v = comb(o, add(addc(g0, 3), mul(J, 2)), r); g0 = addc(g0, 3)
                elif eq(o, J, sub(addc(N_, -3), mul(j, 3))): v = comb(o, L(-1), r); g0 = addc(g0, 3)
        x = sub(addc(n_, -6), mul(sub(i, sub(addc(n_, 1), P)), 2))                    # the bar: depth k = i-(n+1-P)
        b0 = sub(addc(N_, 2), P)
        bcond = add(g0, mul(J, 2)) if "barall" not in MUT else L(10**6)
        if ge(o, i, sub(addc(n_, 1), P)) and ge(o, J, b0) and ge(o, sub(addc(n_, -3), P), J) and o.ge(sub(bcond, addc(x, 3))):
            off = mod3(sub(J, b0)); v = comb(o, addc(x, (1, 0, 2)[off] if "baroff" not in MUT else (0, 1, 2)[off]), r)
        if "tri" not in MUT and ge(o, J, sub(addc(n_, -2), P)) and ge(o, addc(n_, -4), J) and ge(o, i, addc(J, 4)):
            v = comb(o, add(mul(sub(J, i), 2), addc(n_, 2)), r)                       # the triangle
        if v is None: v = top(o, i, J, r)
        if eq(o, i, L(0)) and removed0(o, P, J, r): return False
        return v
    return sparse(o, J, r) or added1(o, P, J, r)                                      # row n+1
def cellval(o, P, i, J, r):
    """value at row (P, i) (i may be < 0: previous period), position d = nJ + r with r any form (normalised here)."""
    if lt(o, i, L(0)): P = addc(P, -1); i = add(i, h_)
    r2, k = normmod(o, r, n_); J2 = addc(J, -k)
    if eq(o, r2, L(0)): return False
    return psiP(o, P, i, J2, r2)
S1 = None
def rule(P, i, J, r):
    S1 = [L(1), L(2), n_, addc(n_, 1)]
    def prop(o):
        me = psiP(o, P, i, J, r); live = False
        for s in S1:
            if eq(o, J, L(0)) and lt(o, r, s):                                        # reflection: (a + d - s, s - d)
                if "norefl" not in MUT and cellval(o, P, sub(add(i, r), s), L(0), sub(s, r)): live = True
            elif cellval(o, P, i, J, sub(r, s)): live = True
            if cellval(o, P, sub(i, s), J, add(r, s)): live = True
        return me == (ge(o, r, L(1)) and not live)
    return prop
def base_case(al, be, rho, pi):
    i = L(al, A=6); J = L(be, Q=3); r = L(rho, R=6); P = L(pi, T=3)
    cons = [L(-1, M=1), i, sub(addc(n_, 1), i), J, sub(add(n_, addc(N_, 2)), J), r, sub(addc(n_, -1), r),
            addc(P, -3), sub(addc(N_, -2), P)]
    return (P, i, J, r), cons
def cases():
    for al in range(6):
        for be in range(3):
            for rho in range(6):
                for pi in range(3): yield al, be, rho, pi
def run_all(sl=None, quiet=False):
    ok = True; leaves = certs = 0; tot = 0.0; nc = 0; cl = list(cases())
    if sl: K, S = sl; cl = cl[K::S]
    for c in cl:
        base, cons = base_case(*c)
        res, fails, dt = lp44.prove(rule(*base), cons, NV)
        nc += 1; ok &= res in ("OK", "empty"); leaves += lp44.STAT["leaves"]; certs += lp44.STAT["cert"]; tot += dt
        if not quiet or res not in ("OK", "empty"):
            print("case alpha %d beta %d rho %d pi %d: %s leaves %d certs %d %.1fs" % (c + (res, lp44.STAT["leaves"],
                  lp44.STAT["cert"], dt)), flush=True)
            for cs, wit in fails[:2]: print("   failing witness (M,A,Q,R,T) =", tuple(str(v) for v in wit), flush=True)
        if quiet and not ok: return ok, nc, leaves, certs, tot
    return ok, nc, leaves, certs, tot
def zone(n, Ps=None):
    M = (n - 5) // 6; N = (n - 1) // 2
    for P in (Ps or range(3, N - 1)):
        for i in range(n + 2):
            for J in range(n + N + 3):
                for r in range(n):
                    yield (i % 6, J % 3, r % 6, P % 3), (M, i // 6, J // 3, r // 6, P // 3), P, i, J, r
def sanity(nlist, Ps=None):
    import psiP241 as S, corner235 as C
    for n in nlist:
        N = (n - 1) // 2; h = n + 2; P1 = max(Ps or [N - 2])
        X = C.xcells(n, (P1 + 1) * h, n * (n + N + 4)); cells = bad = badx = badr = 0; cache = {}
        for c, pt, P, i, J, r in zone(n, Ps):
            base, cons = base_case(*c); o = Conc(pt); assert all(o.ge(x) for x in cons)
            if (P, i, J) not in cache: cache[(P, i, J)] = S.psiP(n, P, i, J)
            v = psiP(o, *base); cells += 1
            bad += v != bool(cache[(P, i, J)][r]); badx += v != bool(X[P * h + i, n * J + r]); badr += not rule(*base)(o)
        print("sanity n %d P %s zone cells %d | evaluator != psiP241 %d | evaluator != true X %d | rule failures %d"
              % (n, "3..%d" % (N - 2) if not Ps else Ps, cells, bad, badx, badr), flush=True)
def lemma():
    """Psi_P(P = 2) == T239's symbolic Psi3 on rows 2h + i, 0 <= i <= n+1, all J <= 4n, all r: in base239's 4 unknowns."""
    setdim(4)
    sys.path.insert(0, os.path.join(H, "../t239_band")); import base239 as B3
    tot = 0.0; ok = True; lv = ce = 0
    for al in range(6):
        for be in range(3):
            for rho in range(6):
                i = L(al, A=6); J = L(be, Q=3); r = L(rho, R=6); P = L(2)
                cons = [L(-1, M=1), i, sub(addc(n_, 1), i), J, sub(mul(n_, 4), J), r, sub(addc(n_, -1), r)]
                a = add(mul(h_, 2), i)
                prop = lambda o, P=P, i=i, J=J, r=r, a=a: psiP(o, P, i, J, r) == (ge(o, r, L(1)) and B3.psi3(o, a, J, r))
                res, fails, dt = lp44.prove(prop, cons, NV); tot += dt; ok &= res in ("OK", "empty")
                lv += lp44.STAT["leaves"]; ce += lp44.STAT["cert"]
                if res not in ("OK", "empty"):
                    print("lemma case alpha %d beta %d rho %d: %s" % (al, be, rho, res), [tuple(map(str, w)) for _, w in fails[:2]])
    print("Lemma (Psi_P at P = 2 == Psi3 on period 2):", "ALL OK" if ok else "SOME FAIL", "| 108 cases | leaves", lv,
          "certificates", ce, "| %.1fs" % tot, flush=True)
    setdim(5)
MUTANTS = ("row0", "rowA", "rowB", "rowB2", "copy", "barall", "baroff", "tri", "trackD", "norefl")
if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "all":
        sl = tuple(map(int, sys.argv[2].split("/"))) if len(sys.argv) > 2 else None
        ok, nc, lv, ce, t = run_all(sl)
        print("Theorem E1%s:" % ("" if not sl else " slice %d/%d" % sl), "ALL OK" if ok else "SOME FAIL", "| cases", nc,
              "| leaves", lv, "infeasibility certificates", ce, "| %.1fs" % t, flush=True)
    elif mode == "lemma": lemma()
    elif mode == "sanity": sanity(list(map(int, sys.argv[2].split(","))))
    elif mode == "mutate":
        for mu in (sys.argv[2].split(",") if len(sys.argv) > 2 else MUTANTS):
            MUT.clear(); MUT.add(mu); diff = fail = 0
            for n in (11, 17):
                for c, pt, P, i, J, r in zone(n):
                    base, cons = base_case(*c); o = Conc(pt)
                    v1 = psiP(o, *base); f1 = not rule(*base)(o)
                    MUT.discard(mu); v0 = psiP(o, *base); MUT.add(mu)
                    diff += v0 != v1; fail += f1
            t0 = time.process_time()
            try: ok = run_all(quiet=True)[0]
            except AssertionError: ok = False
            print("mutation %-7s changes %5d zone cells, concrete rule failures %5d (n = 11, 17) -> %s (%.1fs)"
                  % (mu, diff, fail, "ACCEPTED" if ok else "rejected", time.process_time() - t0), flush=True)
