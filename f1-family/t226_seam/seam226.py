"""seam226.py MODE : the seam lemma of T226 (Phi | seam | F glued solves the F1 table rule), uniform in n = 6M+5, M >= 1.
F1 = ({1,2,n,n+1}, n), N = (n-1)/2, h = n+2.  Cell (a,d), d = nJ + r.  i = a mod h.  Seam coordinate j = J - lamL - i, lamL = N k0 + 1.
The glued field near the seam, H (h-periodic in a, independent of k0 and of a_f):
   Phi side  j < t(i), t(i) = -2 [i >= n]:  block = Phi0(sigma), sigma = (-j-3) mod h, Phi0 = T223's converted q <= 0 content (lat223.content(q=0)),
   F side    j >= t(i):                     block = C(oddl(j)) for i < n, C(evenl(j+2)) for i >= n   (= T32 F at (a, J); by hand, RESULT 3).
THEOREM H (mode prove): for every M >= 1, i in [0,h), j in [-n-6, n+5], r in [0,n): H(cell) = table rule applied to H at the cell's reads
   (a, d-s), (a-s, d+s), s in {1,2,n,n+1}; d >= s always holds here (J >= 4N-6 >= 2), so no reflection read occurs.
Unknowns (lp44 slots): z0 = M, z1 = R (r = 3R+rho), z2 = I (i = 3I+iota), z3 = V (j = 3V+theta), z4 = 0.  Cases rho x iota x theta (27).
 seam226.py prove            : Theorem H (27 cases, lp44 exact prover, Farkas-certified)
 seam226.py concrete NMAX    : evaluator at concrete points vs an independent grid build of H from phi223.content + Fform.F_label
                               (n = 11..NMAX step 6), and the grid rule check of that build
 seam226.py mutate [LIST]    : wrong seams must be rejected (each first shown to break the rule concretely)
 seam226.py geo NLIST        : [computed] G = H on every block of the B_b triangle T (plus its start strip) with j in [-2n-10, 2n+10]
                               (G = gfield226.Gbits, the full Phi | F glue), from cert39.params only (no window build)
"""
import sys, os, time
HD = os.path.dirname(os.path.abspath(__file__))
for p in ("../t44_F1table", "../t223_lattice", "../t39_F1uniform", "../t32_F1wall"): sys.path.insert(0, os.path.join(HD, p))
sys.path.insert(0, HD)
import lp44, lat223
from lp44 import add, sub, mul, addc, mod3, Conc
NV = 5
def L(c=0, M=0, R=0, I=0, V=0): return (c, M, R, I, V, 0)
n_ = L(5, M=6); N_ = L(2, M=3); h_ = L(7, M=6)
SS = [L(1), L(2), n_, addc(n_, 1)]
BIG = mul(n_, 10)                                     # 'J large' (converted): any J > N; a form, so valid for every M
MUT = set()
QLO_TXT = "(2n+18)"
def qlo(n): return 2 * n + 18
normmod, eq, le = lat223.normmod, lat223.eq, lat223.le

def side_t(o, i):
    if "noz" in MUT: return L(0)
    return L(-2 if "zm1" not in MUT else -1) if o.ge(sub(i, addc(n_, -1 if "zrow" in MUT else 0))) else L(0)
def hcomb(o, i, j, r):
    """H at (i, j, r): residue r in [0, n), i in [0, h); j any form."""
    t = side_t(o, i)
    if "shift" in MUT: t = addc(t, 1)
    if o.ge(sub(sub(t, j), L(1))):                                    # Phi side
        s, _ = normmod(o, sub(L(-2 if "sig" in MUT else -3), j), h_)
        k, m = lat223.content(o, L(0), s, BIG)
        assert k == "C"
    elif o.ge(sub(sub(n_, i), L(1))):                                 # i < n: oddl(j)
        jj, _ = normmod(o, addc(j, 1 if "lab1" in MUT else 0), N_); m = addc(mul(jj, 2), -1)
    else:                                                            # i >= n: evenl(j+2)
        jj, _ = normmod(o, addc(j, 1 if "ev1" in MUT else 2), N_); m = addc(mul(jj, 2), -2)
    return lat223.comb(o, m, r)
def rule(o, i, j, r):
    if not o.ge(addc(r, -1)): return False
    for e in SS:
        if "drop%d" % SS.index(e) in MUT: continue
        r2, k = normmod(o, sub(r, e), n_)                            # (a, d-e): r2 = r - e + k n, J' = J - k
        if hcomb(o, i, sub(j, L(k)), r2): return False
        i2, ki = normmod(o, sub(i, e), h_)                           # (a-e, d+e): i2 = i - e + ki h
        r2, k = normmod(o, add(r, e), n_)                            # r2 = r + e + k n, J' = J - k
        j2 = add(sub(j, L(k)), sub(e, mul(h_, ki)))                  # j' = J' - lamL - i2 = j - k + e - ki h
        if hcomb(o, i2, j2, r2): return False
    return True
def forms(rho, iota, theta): return L(rho, R=3), L(iota, I=3), L(theta, V=3)
def cell_prop(rho, iota, theta):
    r, i, j = forms(rho, iota, theta)
    return lambda o: hcomb(o, i, j, r) == rule(o, i, j, r)
def case_cons(rho, iota, theta):
    r, i, j = forms(rho, iota, theta)
    return [L(-1, M=1), r, sub(addc(n_, -1), r), i, sub(addc(h_, -1), i), add(j, addc(n_, 6)), sub(addc(n_, 5), j),
            (0, 0, 0, 0, 0, 1), (0, 0, 0, 0, 0, -1)]
def run_all(quiet=False, stop_first=False, budget=0):
    ok = True; leaves = certs = 0; tot = 0.0; bad = []
    for rho in range(3):
        for iota in range(3):
            for theta in range(3):
                b = time.process_time() + budget if budget else 0
                try: res, fails, dt = lp44.prove(cell_prop(rho, iota, theta), case_cons(rho, iota, theta), NV, b)
                except TimeoutError: res, fails, dt = "TIMEOUT", [], budget
                tot += dt; leaves += lp44.STAT["leaves"]; certs += lp44.STAT["cert"]; ok &= res in ("OK", "empty")
                if not quiet:
                    print("case rho %d iota %d theta %d %s leaves %d LPs %d certs %d %.2fs" % (rho, iota, theta, res, lp44.STAT["leaves"],
                          lp44.STAT["lp"], lp44.STAT["cert"], dt), flush=True)
                    for cs, wit in fails[:2]: print("   failing witness (M,R,I,V) =", tuple(str(v) for v in wit[:4]))
                if res not in ("OK", "empty"):
                    bad.append((rho, iota, theta, res))
                    if stop_first: return ok, leaves, certs, tot, bad
    return ok, leaves, certs, tot, bad

# ---------------- concrete
def Hbits_indep(n, a, J, k0=6):
    """independent concrete H block at row a, column J (lamL = N k0 + 1): phi223.content(q=0) on the Phi side, Fform.F_label on the F side."""
    import phi223, Fform
    N = (n - 1) // 2; h = n + 2; i = a % h; j = J - (N * k0 + 1) - i
    if j < (-2 if i >= n else 0): k, m = phi223.content(n, 0, (-j - 3) % h, 10 ** 6)
    else: k, m = "C", int(Fform.F_label(a, J, n))
    return frozenset(phi223.bits(n, k, m))
def concrete(n, k0=6, grid=True):
    M = (n - 5) // 6; N = (n - 1) // 2; h = n + 2; lam = N * k0 + 1
    bad = cnt = gbad = gcnt = 0
    cache = {}
    def Hc(a, J):
        if (a, J) not in cache: cache[(a, J)] = Hbits_indep(n, a, J, k0)
        return cache[(a, J)]
    for i in range(h):
        for j in range(-n - 6, n + 6):
            for r in range(n):
                o = Conc((M, r // 3, i // 3, j // 3, 0)); cnt += 1
                ev = hcomb(o, L(i % 3, I=3), L(j % 3, V=3), L(r % 3, R=3))
                if ev != (r in Hc(h * 3 + i, j + lam + i)): bad += 1
                if not cell_prop(r % 3, i % 3, j % 3)(o): bad += 1
                if grid:                                              # independent rule on the concrete build
                    a = 3 * h + i; d = n * (j + lam + i) + r; v = r != 0
                    for s in (1, 2, n, n + 1):
                        if not v: break
                        if (r - s) % n in Hc(a, (d - s) // n) or (d + s) % n in Hc(a - s, (d + s) // n): v = False
                    gcnt += 1; gbad += v != (r in Hc(a, d // n))
    return bad, cnt, gbad, gcnt
def geo(nlist):
    """[computed] the q-range of the seam window: over every block of the B_b triangle T (any cell with u >= U0, u + d <= S) with
    j in [-n-6, n+5], the min and max of q (v = a - J - a_f + N - 1 = h q + sigma).  Theorem G needs  -QLO(n) <= q <= 0."""
    import cert39, cone223, gfield226
    out = []
    for n in nlist:
        t0 = time.process_time(); k0 = 8 if n == 11 else 6; D = cert39.params(n, k0); N = (n - 1) // 2; h = n + 2; lam = N * k0 + 1
        af = gfield226.af_rec(n, k0); B = cone223.box(n, D)
        U0 = min(2 * a + n * J for a, J in B); S = max(2 * a + 2 * (n * J + n - 1) for a, J in B)
        qs = []; qpos = [0, 0]
        for a in range((U0 - n * (lam + 2 * h + 12)) // 2 - 2, S // 2 + 2):
            i = a % h
            for j in range(-n - 6, n + 6):
                J = j + lam + i
                if 2 * a + n * J + n - 1 < U0 or 2 * a + 2 * n * J > S: continue
                q = (a - J - af + N - 1) // h; qs.append(q)
                if q >= 1:                                            # outside Theorem G: check the rule for G directly on its T cells
                    for r in range(n):
                        d = n * J + r; u = 2 * a + d
                        if u < U0 or u + d > S: continue
                        v = r != 0
                        for e in (1, 2, n, n + 1):
                            if not v: break
                            if (d - e) % n in gfield226.Gbits(n, k0, a, (d - e) // n, af) or (d + e) % n in gfield226.Gbits(n, k0, a - e, (d + e) // n, af): v = False
                        qpos[0] += 1; qpos[1] += v != (r in gfield226.Gbits(n, k0, a, J, af))
        out.append((n, min(qs), max(qs)))
        print("n=%d k0=%d: seam-window blocks of T: %d, q in [%d, %d]; Theorem G's range [-%s, 0] %s; T cells with q >= 1: %d, G fails the rule at %d | cpu %.1fs"
              % (n, k0, len(qs), min(qs), max(qs), QLO_TXT, "contains it" if -qlo(n) <= min(qs) and max(qs) <= 0 else "does not contain it",
                 qpos[0], qpos[1], time.process_time() - t0), flush=True)
    return out

MUTANTS = ("noz", "zrow", "sig", "lab1", "ev1", "drop0", "drop1", "drop2", "drop3")
CONTROLS = ("zm1", "shift")   # seam moved inside the Phi = F overlap band: the same field, so the prover must ACCEPT and the
                              # evaluator must agree with the unmoved build (0 failures): the seam's position is not unique
if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "prove":
        ok, leaves, certs, tot, bad = run_all()
        print("THEOREM H: ALL OK" if ok else "SOME FAIL %s" % bad, "| leaves", leaves, "infeasibility certificates", certs, "| %.1fs" % tot)
    elif mode == "concrete":
        t0 = time.process_time()
        for n in range(11, int(sys.argv[2]) + 1, 6):
            b, c, gb, gc = concrete(n)
            print("n=%d evaluator failures %d of %d checks | independent grid rule failures %d of %d cells" % (n, b, 2 * c, gb, gc), flush=True)
        print("cpu %.1fs" % (time.process_time() - t0))
    elif mode == "mutate":
        for mu in sys.argv[2].split(",") if len(sys.argv) > 2 else MUTANTS + CONTROLS:
            MUT.clear(); MUT.add(mu)
            conc = [concrete(n, grid=False)[0] for n in (11, 17)]
            ok, leaves, certs, tot, bad = run_all(quiet=True, stop_first=True, budget=30)
            MUT.clear()
            print("mutation %-6s evaluator-vs-build/rule failures n=11,17: %s -> prover %s (%.1fs)" % (mu, conc, "ACCEPTED" if ok else
                  "rejected: case %s" % (bad[0],), tot), flush=True)
    elif mode == "geo": geo(list(map(int, sys.argv[2].split(","))))

# ================= THEOREM G: the full glued field (no [Geo] needed) =================
# G(a, J) = Phi(a, J) if J < cut(a) else F(a, J) (gfield226.Gbits), for the arrival row a_f = r_k0 - N k0 - 2h.
# Near the seam write J = lamL + i + j (lamL = N k0 + 1, i = a mod h) and v = a - J - a_f + N - 1 = h q + sigma (T223); then
# sigma = (-j-3) mod h for every k0 (RESULT 3), q is free.  Unknowns: z0 = M, z1 = R, z2 = I, z3 = V (j = 3V + theta), z4 = q.
# THEOREM G (mode full K0): for every M >= 1 (k0 = 8) resp. M >= 2 (k0 = 6), -(2n+18) <= q <= 0 (G FAILS the rule at some cells with q >= 1: the next out-front;
#   and at q << 0 where Phi is not yet converted at the seam column; see RESULT), i in [0,h), j in [-n-6, n+5], r: G(cell) = rule(G at the reads), k0 = K0.
K0 = [6]
def LG(c=0, M=0, R=0, I=0, V=0, q=0): return (c, M, R, I, V, q)
def gval(o, i, j, q, s, r):
    """G at the block with seam coords (i, j), Phi coords (q, s) (s in [0,h)), residue r."""
    J = add(add(addc(mul(N_, K0[0]), 1), i), j)
    t = side_t(o, i)
    if "shift" in MUT: t = addc(t, 1)
    if o.ge(sub(sub(t, j), L(1))):
        return lat223.cellval(o, q, s, J, r)
    if o.ge(sub(sub(n_, i), L(1))):
        jj, _ = normmod(o, addc(j, 1 if "lab1" in MUT else 0), N_); m = addc(mul(jj, 2), -1)
    else:
        jj, _ = normmod(o, addc(j, 1 if "ev1" in MUT else 2), N_); m = addc(mul(jj, 2), -2)
    return lat223.comb(o, m, r)
def grule(o, i, j, q, s, r):
    if not o.ge(addc(r, -1)): return False
    for e in SS:
        if "drop%d" % SS.index(e) in MUT: continue
        r2, k = normmod(o, sub(r, e), n_)                            # (a, d-e): J' = J - k, v' = v + k
        s2, kq = normmod(o, addc(s, 0) if False else add(s, L(k)), h_)
        if gval(o, i, sub(j, L(k)), add(q, L(-kq)), s2, r2): return False
        i2, ki = normmod(o, sub(i, e), h_)                           # (a-e, d+e): i' = i - e + ki h
        r2, k = normmod(o, add(r, e), n_)                            # J' = J - k, v' = v - e + k
        j2 = add(sub(j, L(k)), sub(e, mul(h_, ki)))
        s2, kq = normmod(o, add(sub(s, e), L(k)), h_)
        if gval(o, i2, j2, add(q, L(-kq)), s2, r2): return False
    return True
def gforms(rho, iota, theta):
    r, i, j = forms(rho, iota, theta)
    q = LG(q=1)
    return r, i, j, q
def gsig(o, j):
    s, _ = normmod(o, sub(L(-3), j), h_); return s
def gprop(rho, iota, theta):
    r, i, j, q = gforms(rho, iota, theta)
    def prop(o):
        s = gsig(o, j)
        return gval(o, i, j, q, s, r) == grule(o, i, j, q, s, r)
    return prop
def gcons(rho, iota, theta):
    r, i, j, q = gforms(rho, iota, theta)
    mmin = 1 if K0[0] == 8 else 2                                     # cert39: k0 = 8 at n = 11, k0 = 6 at n >= 17
    return [L(-mmin, M=1), r, sub(addc(n_, -1), r), i, sub(addc(h_, -1), i), add(j, addc(n_, 6)), sub(addc(n_, 5), j), LG(q=-1), LG(28, M=12, q=1)]
def grun(quiet=False, stop_first=False, budget=0):
    ok = True; leaves = certs = 0; tot = 0.0; bad = []
    for rho in range(3):
        for iota in range(3):
            for theta in range(3):
                b = time.process_time() + budget if budget else 0
                try: res, fails, dt = lp44.prove(gprop(rho, iota, theta), gcons(rho, iota, theta), NV, b)
                except TimeoutError: res, fails, dt = "TIMEOUT", [], budget
                tot += dt; leaves += lp44.STAT["leaves"]; certs += lp44.STAT["cert"]; ok &= res in ("OK", "empty")
                if not quiet:
                    print("k0 %d case rho %d iota %d theta %d %s leaves %d LPs %d certs %d %.2fs" % (K0[0], rho, iota, theta, res,
                          lp44.STAT["leaves"], lp44.STAT["lp"], lp44.STAT["cert"], dt), flush=True)
                    for cs, wit in fails[:2]: print("   failing witness (M,R,I,V,q) =", tuple(str(v) for v in wit))
                if res not in ("OK", "empty"):
                    bad.append((rho, iota, theta, res))
                    if stop_first: return ok, leaves, certs, tot, bad
    return ok, leaves, certs, tot, bad
def gconcrete(n, qlo=-6, qhi=0, grid=True):
    """evaluator vs gfield226.Gbits (the concrete G of the window comparison), and an independent grid rule check on Gbits,
    at rows a with q in [qlo, qhi] for every (i, j) in the window."""
    import gfield226
    k0 = K0[0]; M = (n - 5) // 6; N = (n - 1) // 2; h = n + 2; lam = N * k0 + 1; af = gfield226.af_rec(n, k0)
    cache = {}
    def Gc(a, J):
        if (a, J) not in cache: cache[(a, J)] = frozenset(gfield226.Gbits(n, k0, a, J, af))
        return cache[(a, J)]
    bad = cnt = gbad = 0
    for q in range(qlo, qhi + 1):
        for i in range(h):
            for j in range(-n - 6, n + 6):
                J = lam + i + j; s = (-j - 3) % h
                a = J + af - N + 1 + h * q + s
                assert a % h == i, (n, a, i)
                for r in range(n):
                    o = Conc((M, r // 3, i // 3, j // 3, q)); cnt += 1
                    ri, ii, jj, qq = gforms(r % 3, i % 3, j % 3)
                    if gval(o, ii, jj, qq, gsig(o, jj), ri) != (r in Gc(a, J)): bad += 1
                    if not gprop(r % 3, i % 3, j % 3)(o): bad += 1
                    if grid:
                        d = n * J + r; v = r != 0
                        for e in (1, 2, n, n + 1):
                            if not v: break
                            if (d - e) % n in Gc(a, (d - e) // n) or (d + e) % n in Gc(a - e, (d + e) // n): v = False
                        gbad += v != (r in Gc(a, J))
    return bad, cnt, gbad
if __name__ == "__main__" and sys.argv[1] in ("full", "gconcrete", "gmutate"):
    K0[0] = int(sys.argv[2])
    if sys.argv[1] == "full":
        ok, leaves, certs, tot, bad = grun()
        print("THEOREM G (k0=%d): %s" % (K0[0], "ALL OK" if ok else "SOME FAIL %s" % bad), "| leaves", leaves, "infeasibility certificates", certs, "| %.1fs" % tot)
    elif sys.argv[1] == "gconcrete":
        t0 = time.process_time()
        for n in map(int, sys.argv[3].split(",")):
            ql = -qlo(n) if len(sys.argv) > 4 and sys.argv[4] == "edge" else -6
            b, c, gb = gconcrete(n, qlo=ql, qhi=ql + 6)
            print("k0=%d n=%d q in [%d, %d]:" % (K0[0], n, ql, ql + 6) + " evaluator vs Gbits /  evaluator rule failures %d of %d checks | independent grid rule on Gbits: %d failing of %d cells"
                  % (b, 2 * c, gb, c), flush=True)
        print("cpu %.1fs" % (time.process_time() - t0))
    else:
        for mu in sys.argv[3].split(",") if len(sys.argv) > 3 else ("noz", "zrow", "lab1", "ev1", "drop0", "drop1", "drop2", "drop3", "zm1", "shift"):
            MUT.clear(); MUT.add(mu)
            ns = (17, 23) if K0[0] == 6 else (11, 17)
            conc = [gconcrete(n, qlo=-1, qhi=0, grid=False)[0] for n in ns]
            ok, leaves, certs, tot, bad = grun(quiet=True, stop_first=True, budget=40)
            MUT.clear()
            print("k0=%d mutation %-6s evaluator failures n=%s: %s -> prover %s (%.1fs)" % (K0[0], mu, ",".join(map(str, ns)), conc, "ACCEPTED" if ok else
                  "rejected: case %s" % (bad[0],), tot), flush=True)
if __name__ == "__main__" and sys.argv[1] == "qedge":
    # [computed] where the glued G stops solving the rule in the seam window: failing cells per q, for q in [QA, QB]
    import gfield226, collections
    n = int(sys.argv[2]); QA, QB = int(sys.argv[3]), int(sys.argv[4]); k0 = 8 if n == 11 else 6
    N = (n - 1) // 2; h = n + 2; lam = N * k0 + 1; af = gfield226.af_rec(n, k0); cache = {}; fq = collections.Counter()
    def Gc(a, J):
        if (a, J) not in cache: cache[(a, J)] = frozenset(gfield226.Gbits(n, k0, a, J, af))
        return cache[(a, J)]
    for q in range(QA, QB + 1):
        for i in range(h):
            for j in range(-n - 6, n + 6):
                J = lam + i + j; a = J + af - N + 1 + h * q + (-j - 3) % h
                for r in range(n):
                    d = n * J + r; v = r != 0
                    for e in (1, 2, n, n + 1):
                        if not v: break
                        if (d - e) % n in Gc(a, (d - e) // n) or (d + e) % n in Gc(a - e, (d + e) // n): v = False
                    fq[q] += v != (r in Gc(a, J))
    print("n=%d k0=%d failing cells of G in the seam window by q:" % (n, k0), [(q, fq[q]) for q in range(QA, QB + 1) if fq[q]] or "none")
