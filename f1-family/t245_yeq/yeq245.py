"""yeq245.py MODE : end242's symbolic Y == round228's symbolic Y (T230 Theorem X's reference field) on every cell of
zone(n, -2N, N+1, 5N+4), for EVERY n = 6M+5, M >= 1, with T44's exact prover lp44.  Johnny Paglino, 2026-11-28.  Track T245.

Two symbolic forms of the same field Y (T230 base230.ycode = kmin + lib228.gamcode):
  YE  = end242.Y   : T242's relative-coordinate reduction (k = 1 iff b >= 5 or ..., cut_1, cut_2, Phi_1 / Phi_2 by hand).
  YR  = ysym below : round228's own evaluators (round228.gam = Gamma_k, lat223.content/cellval = Phi), driven by the DEFINITION
        of Y: k = min{k >= 1 : q_k <= -1} (k = 0, Y = F, if q_0 <= -2), q_k = floor(v_k / h), v_k = a - J - a_f(k) + N - 1.
No hand reduction of k enters YR.  The only hand step is the coordinate change (a = h(3N+1-b)+i, a_f(k) from lib228.rk), which is linear
in N after the quadratic terms cancel (the unknown b only ever multiplies h as -h b, a shift of q):
   v_0 = h (3N+3-b) + (-t-2),   v_1 = h (3-b) + (N-2-t),   v_2 = h (3-b-4N) + (2N-2-t),   t = J - i.
`coords` re-derives these three identities from lib228.af_rec (exact integers, polynomial of degree <= 2 in N, checked at 12 values of n,
so they hold for all N) and the q_k floors against lib228's qk on a grid.
Both forms are expressed in the same unknowns (M, A, Q, R, B) and the same residue splits as end242.py (lat223 and eraA240 have the
same 6-tuples, so no translation is needed; round228's 7-tuple form constants are rebound to the 6-tuple frame).
 yeq245.py all [K S]  : prove YE == YR on every cell, zone(n, -2N, N+1, 5N+4): 135 cases (slice K of S optional)
 yeq245.py mutate     : wrong Y variants (on either side) must be rejected
 yeq245.py cross      : concrete n = 11, 17: both symbolic forms cell by cell (and vs base230.ycode as bitmasks at n = 11, 17)
 yeq245.py coords     : the coordinate identities above"""
import sys, os, time
sys.dont_write_bytecode = True
H = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(H, "../t242_end")); sys.path.insert(0, os.path.join(H, "../t228_round"))
import end242 as E
import lp44
from lp44 import add, sub, mul, addc, Conc
import round228 as R, lat223
from eraA240 import L, n_, N_, h_, NV, normmod, eq, lt, ge, Fval
# rebind round228 (7-tuples) to the 6-tuple frame of end242 / lat223 / eraA240 (identical to lat223's own)
R.L = lambda c=0, *a, **k: L(c)
R.n_, R.N_, R.h_ = n_, N_, h_
R.SS = [L(1), L(2), n_, addc(n_, 1)]
lat223.L = lambda c=0, *a, **k: L(c)
lat223.n_, lat223.N_, lat223.h_ = n_, N_, h_
lat223.SS = R.SS
assert R.normmod is lat223.normmod and R.cellval is lat223.cellval
MUT = set()
def le_(o, x, y): return o.ge(sub(y, x))

def ysym(o, i, J, r, b):
    """round228's Y at relative row i (0..n+1), block J, residue r, period parameter b (a = h(3N+1-b) + i).  None if k >= 3."""
    t = sub(J, i)
    s0, k0 = normmod(o, sub(L(-2), t), h_)                    # e_0 = -t-2          q_0 = 3N+3 - b + floor(e_0/h)
    q0 = sub(sub(addc(mul(N_, 3), 3), b), L(k0))
    s1, k1 = normmod(o, sub(addc(N_, -2), t), h_)             # e_1 = N-2-t         q_1 = 3 - b + floor(e_1/h)
    q1 = sub(sub(L(3), b), L(k1))
    s2, k2 = normmod(o, sub(addc(mul(N_, 2), -2), t), h_)     # e_2 = 2N-2-t        q_2 = 3 - b - 4N + floor(e_2/h)
    q2 = sub(sub(sub(L(3), b), mul(N_, 4)), L(k2))
    if le_(o, q0, L(-2 if "k0" not in MUT else -1)): return Fval(o, i, J, r)             # k = 0
    if le_(o, q1, L(-1 if "q1" not in MUT else 0)): k = 1; q, Lam = q0, L(1 if "lam1" not in MUT else 2)
    elif le_(o, q2, L(-1)): k = 2; q, Lam = q1, addc(N_, 1 if "lam" not in MUT else 2)
    else: return None
    R.LAM = Lam; j = sub(sub(J, Lam), i)
    s, _ = normmod(o, sub(L(-3), j), h_)
    assert "lam" in MUT or "lam1" in MUT or s == (s0 if k == 1 else s1)                         # round228's s = (-j-3) mod h is the Phi_{k-1} coordinate of the same cell
    return R.gam(o, q, s, J, i, j, r)

def ycmp(i, J, r, b):
    def prop(o):
        v = ysym(o, i, J, r, b)
        return v is not None and E.Y(o, i, J, r, b) == v
    return prop
def base_case(cls, al, be, rho, ga):
    """end242.base_case's zone for  -2N <= b <= N+1,  0 <= J <= 5N+4  (same unknowns, classes and residue splits)."""
    J = L(be, Q=3); r = L(rho, R=3); b = L(ga, B=3)
    cons = [L(-1, M=1), J, sub(addc(mul(N_, 5), 4), J), r, sub(addc(n_, -1), r), sub(b, mul(N_, -2)), sub(addc(N_, 1), b)]
    if cls == "REG": i = L(al, A=3); cons += [i, sub(addc(n_, -1), i)]
    elif cls == "RN": i = n_; cons += [L(A=1), L(A=-1)]
    else: i = addc(n_, 1); cons += [L(A=1), L(A=-1)]
    return (i, J, r, b), cons
def run_all(quiet=False, only=None):
    ok = True; leaves = certs = nc = 0; tot = 0.0
    for k, (cls, al, be, rho, ga) in enumerate(E.cases()):
        if only is not None and k % only[1] != only[0]: continue
        base, cons = base_case(cls, al, be, rho, ga)
        res, fails, dt = lp44.prove(ycmp(*base), cons, NV, 0)
        nc += 1; ok &= res == "OK"; leaves += lp44.STAT["leaves"]; certs += lp44.STAT["cert"]; tot += dt
        if not quiet or res != "OK":
            print("case %-3s alpha %d beta %d rho %d gamma %d: %s leaves %d certs %d %.1fs" % (cls, al, be, rho, ga, res,
                  lp44.STAT["leaves"], lp44.STAT["cert"], dt), flush=True)
            for cs, wit in fails[:2]: print("   failing witness (M,A,Q,R,B) =", tuple(str(v) for v in wit), flush=True)
        if quiet and not ok: break
    return ok, nc, leaves, certs, tot

def cross(nlist):
    for n in nlist:
        N = (n - 1) // 2; cells = bad = none = 0; t0 = time.process_time()
        for cls, al, be, rho, ga, pt, b, i, J, r in E.zone(n, -2 * N, N + 1, 5 * N + 4):
            base, cons = base_case(cls, al, be, rho, ga); o = Conc(pt)
            assert all(o.ge(c) for c in cons)
            v = ysym(o, *base); cells += 1; none += v is None; bad += v is None or v != E.Y(o, *base)
        print("cross n %d: YE != YR on %d of %d cells of zone(n, -2N, N+1, 5N+4) (k >= 3 on %d) | cpu %.0fs"
              % (n, bad, cells, none, time.process_time() - t0), flush=True)
def numpy_cross(nlist):
    """YR vs T230's own numpy base230.ycode (bitmask per block), concrete n."""
    sys.path.insert(0, os.path.join(H, "../t230_base"))
    import numpy as np, base230 as B
    for n in nlist:
        N = (n - 1) // 2; h = n + 2
        # per-block bitmask comparison
        cells = bad = 0
        for cls, al, be, rho, ga, pt, b, i, J, r in E.zone(n, -2 * N, N + 1, 5 * N + 4):
            if r != 0: continue
            a = h * (3 * N + 1 - b) + i; code = int(B.ycode(n, np.array([a]), np.array([J]))[0]); sym = 0
            for rr in range(n):
                base, cons = base_case(cls, al, be, rr % 3, ga); o = Conc((pt[0], pt[1], pt[2], rr // 3, pt[4]))
                v = ysym(o, *base)
                if v: sym |= 1 << rr
            cells += 1; bad += sym != code
        print("numpy n %d: YR bitmask != base230.ycode on %d of %d blocks" % (n, bad, cells), flush=True)
def coords():
    import lib228 as Lb
    ok = True
    for n in range(11, 11 + 6 * 12, 6):
        N = (n - 1) // 2; h = n + 2
        for b in (-2 * N, -N, 0, 3, N + 1):
            for i in (0, 1, n, n + 1):
                for J in (0, 1, N, 3 * N, 5 * N + 4):
                    t = J - i; a = h * (3 * N + 1 - b) + i
                    v = [a - J - Lb.af_rec(n, k) + N - 1 for k in range(3)]
                    f = [h * (3 * N + 3 - b) - t - 2, h * (3 - b) + N - 2 - t, h * (3 - b - 4 * N) + 2 * N - 2 - t]
                    ok &= v == f
    for n in (11, 17, 23):
        N = (n - 1) // 2; h = n + 2; bad = 0
        for b in range(-2 * N, N + 2):
            for i in range(n + 2):
                for J in range(5 * N + 5):
                    a = h * (3 * N + 1 - b) + i; t = J - i
                    for k, (e, c) in enumerate(((-t - 2, 3 * N + 3 - b), (N - 2 - t, 3 - b), (2 * N - 2 - t, 3 - b - 4 * N))):
                        bad += Lb.af_rec  and ((a - J - Lb.af_rec(n, k) + N - 1) // h != c + e // h)
    print("coords: v_k identities (k = 0, 1, 2) exact at 12 values of n; q_k floors vs lib228.af_rec on grids n = 11, 17, 23, mismatches", bad,
          "->", "OK" if ok and bad == 0 else "FAIL")
if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "all":
        only = (int(sys.argv[2]), int(sys.argv[3])) if len(sys.argv) > 3 else None
        ok, nc, lv, ce, t = run_all(quiet=only is not None, only=only)
        print("YE == YR on zone(n, -2N, N+1, 5N+4), all n = 6M+5, M >= 1" + ("" if only is None else " slice %d of %d" % only) + ":",
              "ALL OK" if ok else "SOME FAIL", "| cases", nc, "| leaves", lv, "infeasibility certificates", ce, "| %.1fs" % t)
    elif mode == "mutate":
        allrej = True
        for side, mu in (("YE", "philab"), ("YR", "lam1"), ("YR", "lam")):
            MUT.clear(); E.MUT.clear(); (E.MUT if side == "YE" else MUT).add(mu); t0 = time.process_time(); cells = diff = 0
            for cls, al, be, rho, ga, pt, b, i, J, r in E.zone(11, -10, 6, 29):
                base, cons = base_case(cls, al, be, rho, ga); o = Conc(pt); cells += 1
                v = ysym(o, *base); diff += v is None or v != E.Y(o, *base)
            ok = run_all(quiet=True)[0]; allrej &= not ok
            print("mutation %s %-6s: concrete mismatches %5d of %d cells (n = 11) -> %s | %.0fs"
                  % (side, mu, diff, cells, "ACCEPTED" if ok else "rejected", time.process_time() - t0), flush=True)
        MUT.clear(); E.MUT.clear()
        print("rejected" if allrej else "SOME ACCEPTED")
    elif mode == "cross": cross((11, 17)); numpy_cross((11,))
    elif mode == "coords": coords()
