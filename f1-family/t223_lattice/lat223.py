"""lat223.py MODE : uniform-in-n proof that the T223 boundary field Phi solves the F1 table rule at every cell d >= 0.
F1 = ({1,2,n,n+1}, n), n = 6M+5, M >= 1, N = (n-1)/2 = 3M+2, h = n+2.  Cells (a,d), d = nJ + r, 0 <= r < n.
Table rule (zgen.py, in (a,d)):  Z(a,d) = [r != 0] and not OR_s { Z(a, d-s) if d >= s ;  Z(a+d-s, s-d) if d < s (reflection) ;
                                                                  Z(a-s, d+s) },  s in {1, 2, n, n+1}.
Phi (LATTICE.md 2, concrete twin phi223.content): block (a,J), tau = a-J, v = tau - a_f + N - 1 = h q + sigma, 0 <= sigma < h.
The block content is a comb C(m), a gap-7 comb D(m) = C(m) minus {m+4}, or T = C(-2) minus {n-3}, given by (q, sigma, J).
a_f only translates a, so it is not an unknown.
THEOREM (this file, mode all): for every M >= 1, every block (q, sigma, J) with J >= 0 and every residue r, the value Phi assigns to
the cell equals the table rule applied to Phi's values at the cell's reads.
Unknowns: z0 = M, z1 = R (r = 3R + rho), z2 = S (sigma = 3S + theta), z3 = q, z4 = J.  Top cases rho x theta (9).
Every read is (a', d') with d' = d + e normalised into (J', r') and sigma' = sigma + (a'-a) - (J'-J) normalised mod h (carry into q):
all linear forms; every residue mod 3 used is asserted by lp44.mod3.  Prover: m11/t44_F1table/lp44.py (exact, Farkas-certified).
 lat223.py all              : the theorem (9 cases)
 lat223.py concrete NMAX    : the same evaluator at concrete points (n = 11..NMAX step 6, q in [-3, N+3], all sigma, J <= 2N+4, all r)
                              against an independent grid evaluation of the rule on phi223.phi; plus evaluator content == phi223.content
 lat223.py mutate           : wrong closed forms must be rejected (each first shown to break the rule at a concrete n)
"""
import sys, os, time
H = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(H, "..", "t44_F1table")); sys.path.insert(0, H)
import lp44
from lp44 import add, sub, mul, addc, mod3, Conc
NV = 5
def L(c=0, M=0, R=0, S=0, q=0, J=0): return (c, M, R, S, q, J)
n_ = L(5, M=6); N_ = L(2, M=3); h_ = L(7, M=6)
SS = [L(1), L(2), n_, addc(n_, 1)]
MUT = set()

def normmod(o, x, base, lo=0):
    """x + k*base in [lo, lo+base); returns (x', k)."""
    k = 0
    while o.ge(sub(L(lo - 1), x)): x = add(x, base); k += 1
    while o.ge(sub(x, addc(base, lo))): x = sub(x, base); k -= 1
    return x, k
def eq(o, x, y): return o.ge(sub(x, y)) and o.ge(sub(y, x))
def le(o, x, y): return o.ge(sub(y, x))

def content(o, q, s, J):
    """Phi's block content: (kind, m [, removed residue]).  q, s, J linear forms (s already in [0, h))."""
    two_n = mul(n_, 2)
    if le(o, s, addc(N_, -1)):                                     # even class
        thr = sub(sub(addc(N_, -1), s), q)                         # converted iff J > N-1-s-q
        if "noconv" in MUT: thr = addc(thr, 10**6)
        if "convlate" in MUT: thr = addc(thr, 1)
        if o.ge(sub(sub(J, thr), L(1))):
            if o.ge(addc(s, -1)): return ("C", sub(addc(n_, -2), mul(s, 2)))
            return ("C", L(-1))
        return ("C", sub(addc(n_, -5), mul(s, 2)))
    if eq(o, s, N_): return ("C", L(-1))
    qlo = 1 if "qlo2" in MUT else 0
    if le(o, q, L(qlo)):                                           # before the phase slip: P_L emission
        if le(o, s, mul(N_, 2)): return ("C", sub(addc(two_n, -3), mul(s, 2)))
        return ("C", L(-3)) if eq(o, s, addc(mul(N_, 2), 1)) else ("C", L(-2))
    if eq(o, s, addc(N_, 1)): return ("C", L(-3))
    if eq(o, s, addc(mul(N_, 2), 2)): return ("C", L(-2))
    if o.ge(sub(q, N_)):                                           # after the slip: P_L emission shifted by N+1
        if eq(o, s, addc(N_, 2)): return ("C", L(-2))
        return ("C", sub(two_n, mul(s, 2)))
    x = add(addc(N_, 2 if "xpos" in MUT else 1), q)               # X track position, 1 <= q <= N-1
    if eq(o, s, addc(N_, 2)):
        if eq(o, q, L(1)): return ("C", L(-2)) if "noT" in MUT else ("T", L(-2))
        return ("C", L(-2))
    if o.ge(sub(sub(x, s), L(1))): return ("C", sub(two_n, mul(s, 2)))
    if eq(o, s, x):
        if "noD" in MUT: return ("C", sub(addc(two_n, -3), mul(s, 2)))
        return ("D", sub(addc(two_n, -3), mul(s, 2)))
    if le(o, s, mul(N_, 2)): return ("C", sub(addc(two_n, -3), mul(s, 2)))
    return ("C", L(-3))

def comb(o, m, r):
    if not o.ge(addc(r, -1)): return False
    gap = 7 if "gap7" in MUT else 4
    if mod3(sub(r, m)) == 0 and o.ge(sub(m, r)): return True
    return mod3(sub(sub(r, m), L(1))) == 0 and o.ge(sub(r, addc(m, gap)))
def cellval(o, q, s, J, r):
    k, m = content(o, q, s, J)
    if not comb(o, m, r): return False
    if k == "D" and eq(o, r, addc(m, 4)): return False
    if k == "T" and eq(o, r, addc(n_, -3)): return False
    return True
def read(o, q, s, J, r, da, dd):
    """value of Phi at (a+da, d+dd) relative to the cell (q, s, J, r); da, dd linear forms. None if d+dd < 0."""
    r2, kJ = normmod(o, add(r, dd), n_)
    J2 = add(J, L(-kJ))
    if not o.ge(J2): return None
    s2 = add(s, add(da, L(kJ)))                                    # sigma' = sigma + da - (J'-J), J'-J = -kJ
    s2, kq = normmod(o, s2, addc(h_, 1) if "per" in MUT else h_)
    q2 = add(q, L(-kq))
    return cellval(o, q2, s2, J2, r2)
def rule(o, q, s, J, r):
    if not o.ge(addc(r, -1)): return False                         # n | d
    for e in SS:
        if "drop%d" % SS.index(e) in MUT: continue
        v = read(o, q, s, J, r, L(0), mul(e, -1))                   # (a, d-e)
        if v is None:                                               # d < e: reflection (a+d-e, e-d); here J = 0 or (J = 1, r = 0)
            if "norefl" in MUT: v = False
            else:
                # d = nJ + r with nJ + r < e <= n+1 and r >= 1 forces J = 0, d = r
                v = read(o, q, s, J, r, sub(r, e), sub(sub(e, r), r))   # target d' = e - r: dd = e - 2r ; a' = a + r - e
        if v: return False
        if read(o, q, s, J, r, mul(e, -1), e): return False         # (a-e, d+e)
    return True
def cell_prop(rho, theta):
    r = L(rho, R=3); s = L(theta, S=3); q = L(q=1); J = L(J=1)
    def prop(o):
        return cellval(o, q, s, J, r) == rule(o, q, s, J, r)
    return prop
def case_cons(rho, theta):
    r = L(rho, R=3); s = L(theta, S=3); J = L(J=1)
    return [L(-1, M=1), r, sub(addc(n_, -1), r), s, sub(addc(h_, -1), s), J]
def run_all(quiet=False, stop_first=False, budget=0):
    ok = True; leaves = certs = 0; tot = 0.0; bad = []
    for rho in range(3):
        for theta in range(3):
            try: res, fails, dt = lp44.prove(cell_prop(rho, theta), case_cons(rho, theta), NV, budget)
            except TimeoutError: res, fails, dt = "TIMEOUT", [], budget
            tot += dt; leaves += lp44.STAT["leaves"]; certs += lp44.STAT["cert"]; ok &= res in ("OK", "empty")
            if not quiet:
                print("case rho", rho, "theta", theta, res, "leaves", lp44.STAT["leaves"], "LPs", lp44.STAT["lp"], "certs", lp44.STAT["cert"],
                      "bb", lp44.STAT["bb"], "%.2fs" % dt, flush=True)
                for cs, wit in fails[:2]: print("   failing witness (M,R,S,q,J) =", tuple(str(v) for v in wit))
            if res not in ("OK", "empty"):
                bad.append((rho, theta, res))
                if stop_first: return ok, leaves, certs, tot, bad
    return ok, leaves, certs, tot, bad

# ---------------- concrete checks
def grid_rule_fails(n, af=0, qlo=-3, qhi=None, Jmax=None):
    """independent check: build phi223.phi on a grid of rows/columns and apply the table rule exactly as zgen does
    (reads (a, d-s) for d >= s, (a+d-s, s-d) for d < s, (a-s, d+s)); count cells (rows of q in [qlo, qhi]) where Phi != rule."""
    import phi223
    N = (n - 1) // 2; h = n + 2
    if qhi is None: qhi = N + 3
    if Jmax is None: Jmax = 2 * N + 4
    cache = {}
    def Z(a, d):
        J, r = divmod(d, n); key = (a, J)
        if key not in cache:
            k, m = phi223.phi(n, af, a, J); cache[key] = phi223.bits(n, k, m)
        return r in cache[key]
    bad = 0; cells = 0
    a0 = af - N + 1 + h * qlo; a1 = af - N + 1 + h * (qhi + 1) + Jmax
    for a in range(a0, a1):
        for d in range(0, n * (Jmax + 1)):
            cells += 1
            v = d % n != 0
            for s in (1, 2, n, n + 1):
                if not v: break
                if (d >= s and Z(a, d - s)) or (d < s and Z(a + d - s, s - d)) or Z(a - s, d + s): v = False
            bad += v != Z(a, d)
    return bad, cells
def concrete_eval(n, qlo=-3, qhi=None, Jmax=None):
    """this file's evaluator at concrete points: (#cells where cell_prop fails, #content mismatches vs phi223.content)."""
    import phi223
    M = (n - 5) // 6; N = (n - 1) // 2; h = n + 2
    if qhi is None: qhi = N + 3
    if Jmax is None: Jmax = 2 * N + 4
    bad = cmis = cnt = 0
    for q in range(qlo, qhi + 1):
        for s in range(h):
            for J in range(Jmax + 1):
                o = Conc((M, 0, s // 3, q, J))
                k, m = content(o, L(q=1), L(s % 3, S=3), L(J=1))
                mv = m[0] + sum(a * b for a, b in zip(m[1:], (M, 0, s // 3, q, J)))
                if (k, mv) != phi223.content(n, q, s, J): cmis += 1
                for r in range(n):
                    o = Conc((M, r // 3, s // 3, q, J)); cnt += 1
                    if not cell_prop(r % 3, s % 3)(o): bad += 1
    return bad, cmis, cnt

MUTANTS = ("noconv", "convlate", "qlo2", "noT", "noD", "xpos", "per", "gap7", "norefl", "drop0", "drop1", "drop2", "drop3")
if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "all":
        ok, leaves, certs, tot, bad = run_all()
        print("ALL OK" if ok else "SOME FAIL %s" % bad, "| leaves", leaves, "infeasibility certificates", certs, "| %.1fs" % tot)
    elif mode == "concrete":
        nmax = int(sys.argv[2]); t0 = time.process_time(); out = []
        for n in range(11, nmax + 1, 6):
            b, cm, cnt = concrete_eval(n)
            gb, gc = grid_rule_fails(n) if n <= 35 else (0, 0)
            out.append((n, b, cm, gb))
            print("n=%d evaluator failing cells %d of %d | content != phi223 %d | independent grid rule check: %s" %
                  (n, b, cnt, cm, ("%d failing of %d cells" % (gb, gc)) if gc else "skipped (n > 35)"), flush=True)
        print("concrete n = 11..%d: deviations %s; cpu %.1fs" % (nmax, [x for x in out if any(x[1:])], time.process_time() - t0))
    elif mode == "mutate":
        for mu in sys.argv[2].split(",") if len(sys.argv) > 2 else MUTANTS:
            MUT.clear(); MUT.add(mu)
            conc = [concrete_eval(n, Jmax=12)[0] for n in (11, 17)]
            ok, leaves, certs, tot, bad = run_all(quiet=True, stop_first=True, budget=30)
            print("mutation %-9s concrete failing cells n=11,17: %s -> prover %s (%.1fs)" % (mu, conc, "ACCEPTED" if ok else
                  "rejected: case (rho,theta)=(%d,%d) %s" % bad[0], tot), flush=True)
