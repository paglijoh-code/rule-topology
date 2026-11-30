"""bulk271.py MODE : uniform-in-n proof that the far-field closed form Y (T262 row form, t1 a free parameter) solves the bulk
rule of G4 = ({2,3,4,n,n+2}, n) for EVERY n = 3 (mod 6), n >= 9, and every t1 with 0 <= t1 <= q-2.  Template: T44 bulk44.py.

Closed form (q = n+4, p = n(n+1)/2, N' = (n+1)/2, K0 = (n-5)/2).  Row coordinate t in [0,q): the chain index of i = a mod q,
i = 2t+1 (mod q).  Column d = nJ + r, 0 <= r < n, J mod N'.  With u = t - t1:
    e = n(t+1) + 9 (u < 0),  n(t-1) + 7 (u in {0,1}),  n(t-2) + 9 (u >= 2)          [= T262's n+9+nt-delta(u)]
    x = (d - e) mod p,  k = min(floor(x/q), K0),  y = x - kq,  L = q+6 if k = K0 else q,
    Y = [r != 0] [y mod 6 in {0,1}] [y <= L-2].
Bulk rule at (a,d):  Y(a,d) = [r != 0] and no s in S with Y(a, d-s) or Y(a-s, d+s).  A row shift a -> a-s is t -> t + tau_s (mod q),
tau = -s/2 mod q:  s = 2: -1, 3: (q-3)/2, 4: -2, n: +2, n+2: +1.
Unknowns (integers): z0 = M >= 1 (n = 6M+3), z1 = R (r = 6R+rho), z2 = Q (J = 3Q+th), z3 = U (t = 3U+ta), z4 = T (= t1).
Every mod-6 residue used is that of a form whose unknown coefficients are multiples of 6 (asserted).  Top cases rho x th x ta = 54.
 bulk271.py all          : prove all 54 cases
 bulk271.py sanity NMAX  : the same evaluator with a concrete oracle, against conc.block (all t1) and the rule, n = 9..NMAX
 bulk271.py mutate       : wrong closed forms must change cells and be rejected
 bulk271.py cross        : on mutated fields (which violate the rule) and on Y, the symbolic right-hand side
                           [r != 0] and no read set, cell by cell with a concrete oracle, equals the right-hand side
                           computed from the field's (i, d) array by array shifts (independent of TAU, SD); n = 9, 15, 21"""
import sys, os, time
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(H, "..", "t44_F1table")); sys.path.insert(0, H)
import lp44, lp271
from lp44 import add, sub, mul, addc, Conc
NV = 5
def L(c=0, M=0, R=0, Q=0, U=0, T=0): return (c, M, R, Q, U, T)
n_ = L(3, 6); q_ = L(7, 6); N_ = L(2, 3); K0_ = L(-1, 3)
MUT = set()
def mod6(F):
    assert all(v % 6 == 0 for v in F[1:]), ("mod6 of a form with free residue", F)
    return F[0] % 6
def normmod(o, x, base, lo=0):
    k = 0
    while o.ge(sub(L(lo - 1), x)): x = add(x, base); k += 1          # x < lo
    while o.ge(sub(x, addc(base, lo))): x = sub(x, base); k -= 1     # x >= lo + base
    return x, k
def eq(o, x, y): return o.ge(sub(x, y)) and o.ge(sub(y, x))
def val(o, t, J, r):
    """Y at row coordinate t in [0,q), block J in [0,N'), residue r in [0,n)."""
    if not o.ge(addc(r, -1)): return False                              # r = 0: multiple of n deleted
    u = sub(t, L(T=1))
    dlo = 2 if "dshift" in MUT else 1
    if not o.ge(u): E, f = addc(t, 1), 9                                # u < 0
    elif o.ge(sub(L(dlo), u)): E, f = addc(t, -1), (8 if "f8" in MUT else 7)   # u in {0,1}
    else: E, f = addc(t, -2), 9                                         # u >= 2
    rp = addc(r, -f); X = sub(J, E)
    if not o.ge(rp): rp = add(rp, n_); X = addc(X, -1)                  # borrow
    W, _ = normmod(o, X, N_)                                            # x = n W + rp, 0 <= W < N', 0 <= rp < n
    g = sub(rp, mul(W, 4))                                              # x = q W + g
    g2, kk = normmod(o, g, q_); k0 = addc(W, -kk)                    # floor(x/q) = W - kk, y0 = g2 = g + kk q
    K0 = addc(K0_, -1) if "cap" in MUT else K0_
    Lext = 5 if "L5" in MUT else (1 if "L1" in MUT else 6)
    if o.ge(sub(K0, k0)) and not eq(o, k0, K0):                         # k0 < K0
        y, Lc = g2, q_
    else:                                                               # k = K0: y = (W - K0) q + g
        j = None
        for jj in range(0, 5):
            if eq(o, sub(W, K0), L(jj)): j = jj; break
        assert j is not None, "W - K0 outside 0..4"
        y, Lc = add(mul(q_, j), g), addc(q_, Lext)
    res = mod6(y)
    if "comb3" in MUT: ok6 = res in (0, 1, 2)
    else: ok6 = res in (0, 1)
    return ok6 and o.ge(sub(addc(Lc, -2), y))
TAU = {2: L(-1), 3: L(2, 3), 4: L(-2), "n": L(2), "n2": L(1)}
SD = {2: L(2), 3: L(3), 4: L(4), "n": n_, "n2": addc(n_, 2)}
def read(o, base, tau, sd):
    t, J, r = base
    r2, kJ = normmod(o, add(r, sd), n_)
    J2, _ = normmod(o, sub(J, L(kJ)), N_)
    t2, _ = normmod(o, add(t, tau), q_)
    return val(o, t2, J2, r2)
def reads():
    R = []
    for s in (2, 3, 4, "n", "n2"):
        R.append((L(0), mul(SD[s], -1)))                                 # (a, d - s)
        tau = TAU[s]
        if "tau3" in MUT and s == 3: tau = L(3, 3)
        R.append((tau, SD[s]))                                           # (a - s, d + s)
    return R
def rule(base):
    def prop(o):
        t, J, r = base
        me = val(o, t, J, r)
        want = o.ge(addc(r, -1)) and not any(read(o, base, tau, sd) for tau, sd in reads())
        return me == want
    return prop
def base_case(rho, th, ta):
    r = L(rho, R=6); J = L(th, Q=3); t = L(ta, U=3); T = L(T=1)
    tmax = 1 if "t1max" in MUT else 2
    cons = [L(-1, M=1), r, sub(addc(n_, -1), r), J, sub(addc(N_, -1), J), t, sub(addc(q_, -1), t), T, sub(addc(q_, -tmax), T)]
    return (t, J, r), cons
def run_all(quiet=False):
    allok = True; tot = 0; leaves = 0; certs = 0; lps = 0
    for rho in range(6):
        for th in range(3):
            for ta in range(3):
                base, cons = base_case(rho, th, ta)
                r0 = dict(lp271.RSTAT)
                res, fails, dt = lp271.prove(rule(base), cons, NV)
                tot += dt; leaves += lp44.STAT["leaves"]; certs += lp44.STAT["cert"]; lps += lp44.STAT["lp"]
                allok &= res in ("OK", "empty")
                if not quiet:
                    print("case rho", rho, "th", th, "ta", ta, res, "leaves", lp44.STAT["leaves"], "LPs", lp44.STAT["lp"],
                          "certs", lp44.STAT["cert"], "maxdepth", lp44.STAT["maxdepth"],
                          "capped regions resolved", lp271.RSTAT["resolved"] - r0["resolved"], "%.1fs" % dt, flush=True)
                    for cs, wit, why in fails[:2]: print("   failing", why, "(M,R,Q,U,T) =", tuple(str(v) for v in wit))
    return allok, leaves, certs, lps, tot
def concrete(n, t, J, r, t1):
    M = (n - 3) // 6; base, cons = base_case(r % 6, J % 3, t % 3); o = Conc((M, r // 6, J // 3, t // 3, t1))
    assert all(o.ge(c) for c in cons)
    return o, base
def sanity(nmax):
    import numpy as np; from conc import block
    for n in range(9, nmax + 1, 6):
        q = n + 4; Np = (n + 1) // 2; p = n * Np; bad = badr = cells = 0
        tof = [((i - 1) // 2 if i % 2 else (i - 1 + q) // 2) for i in range(q)]
        for t1 in range(0, q - 1):
            B = block(n, t1)
            for i in range(q):
                t = tof[i]
                for d in range(p):
                    J, r = divmod(d, n); o, base = concrete(n, t, J, r, t1)
                    cells += 1
                    if val(o, *base) != bool(B[i, d]): bad += 1
                    if not rule(base)(o): badr += 1
        print("sanity n", n, "t1 = 0..q-2, cells", cells, "evaluator != conc.block:", bad, " rule failures:", badr, flush=True)
def cross():
    import numpy as np
    for mu in ("f8", "dshift", "cap", "L5", "comb3", None):
        MUT.clear()
        if mu: MUT.add(mu)
        for n in (9, 15, 21):
            q = n + 4; Np = (n + 1) // 2; p = n * Np; S = (2, 3, 4, n, n + 2)
            tof = [((i - 1) // 2 if i % 2 else (i - 1 + q) // 2) for i in range(q)]
            for t1 in (0, 5, q - 2):
                Bm = np.zeros((q, p), bool)
                for i in range(q):
                    for d in range(p):
                        J, r = divmod(d, n); o, base = concrete(n, tof[i], J, r, t1); Bm[i, d] = val(o, *base)
                bad = np.zeros_like(Bm)
                for s_ in S: bad |= np.roll(Bm, s_, axis=1) | np.roll(np.roll(Bm, s_, axis=0), -s_, axis=1)
                wantN = (np.arange(p) % n != 0)[None, :] & ~bad
                dif = 0
                for i in range(q):
                    for d in range(p):
                        J, r = divmod(d, n); o, base = concrete(n, tof[i], J, r, t1)
                        wantS = o.ge(addc(base[2], -1)) and not any(read(o, base, tau, sd) for tau, sd in reads())
                        dif += wantS != bool(wantN[i, d])
                print("cross field", mu or "Y", "n", n, "t1", t1, "rule_violations", int((wantN != Bm).sum()),
                      "symbolic_RHS_vs_array_RHS_mismatch", dif, flush=True)
    MUT.clear()
if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "all":
        ok, leaves, certs, lps, tot = run_all()
        print("ALL OK" if ok else "SOME FAIL", "| leaves", leaves, "LPs", lps, "infeasibility certificates", certs, "| %.1fs" % tot)
        print("capped B&B regions:", lp271.RSTAT)
    elif mode == "sanity": sanity(int(sys.argv[2]))
    elif mode == "cross": cross()
    elif mode == "mutate":
        for mu in sys.argv[2:] or ("f8", "dshift", "cap", "L1", "L5", "comb3", "tau3", "t1max"):
            MUT.clear(); MUT.add(mu); diff = 0
            if mu not in ("tau3", "t1max"):
                for n in (9, 15):
                    q = n + 4; Np = (n + 1) // 2
                    for t1 in (0, 3, q - 2):
                        for t in range(q):
                            for J in range(Np):
                                for r in range(n):
                                    o, base = concrete(n, t, J, r, t1); v1 = val(o, *base)
                                    MUT.discard(mu); v0 = val(o, *base); MUT.add(mu); diff += v0 != v1
            ok, leaves, _, _, _ = run_all(quiet=True)
            print("mutation %-7s changes %5d cells (n = 9, 15; t1 = 0, 3, q-2) -> %s" % (mu, diff, "ACCEPTED (bad)" if ok else "rejected"), flush=True)
