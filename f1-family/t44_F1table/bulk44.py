"""bulk44.py MODE : uniform-in-n proof that T32's closed-form fields F, P_L, P_R (m11/t32_F1wall/Fform.py) solve the bulk
rule of F1 = ({1,2,n,n+1}, n) for EVERY n = 5 (mod 6), n >= 11.  Replaces T39 section 4's unfinished zone argument.

Bulk rule at (a,d), d = nJ + r (0 <= r < n):  Z(a,d) = [r != 0] and no s in {1,2,n,n+1} with Z(a,d-s) or Z(a-s,d+s).
Unknowns (integers): z0 = M >= 1 (n = 6M+5, N = 3M+2, h = 6M+7), z1 = R (r = 3R + rho), z2 = Q (w = 3Q + th or K = 3Q + th),
z3 = I (i = a mod h, F only).  Field coordinates:
  F  : i = a mod h and w = (J - i - 1) mod N; label oddl = 2w-1 if i < n, else 2((w+2) mod N) - 2   [= evenl(J), evenl(J-1)]
  P_R: K = (J - a - kappa) mod h; label oddl(K) for K < n, -2 at K = n, -3 at K = n+1
  P_L: K as above; evenl(K) for K <= N, -3 at K = N+1, oddl(K-N-2) for K >= N+2
A cell value is comb(label, r) (r = 0: N).  A read (a - sa, d + sd) has r' = r + sd normalised into [0,n) with dJ carries, and
  F : i' = i - sa (+h if negative, wr = 1), w' = w + dJ + sa - h wr  (mod N);   P: K' = K + dJ + sa (mod h).
Each comparison is a linear atom; every residue mod 3 used is that of a form whose unknown coefficients are multiples of 3
(asserted).  The exact prover lp44 (= prove.py's engine) decides every branch.  Top cases: field x rho x th (27).
 bulk44.py all          : prove all 27 cases
 bulk44.py sanity NMAX  : the same evaluator, concrete oracle, against Fform on full periods for n = 11..NMAX (n = 5 mod 6)
 bulk44.py mutate       : wrong closed forms must be rejected"""
import sys, os, time
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H)
import lp44
from lp44 import add, sub, mul, addc, mod3, Conc
NV = 4
def L(c=0, M=0, R=0, Q=0, I=0): return (c, M, R, Q, I)
n_ = L(5, 6); N_ = L(2, 3); h_ = L(7, 6)
MUT = set()                      # mutation switches (mutate mode)

def normmod(o, x, base, lo=0):
    """x + k*base in [lo, lo+base) ; returns (x', k).  base a linear form > 0."""
    k = 0
    while o.ge(sub(L(lo - 1), x)): x = add(x, base); k += 1          # x < lo
    while o.ge(sub(x, addc(base, lo))): x = sub(x, base); k -= 1     # x >= lo + base
    return x, k
def eq(o, x, y): return o.ge(sub(x, y)) and o.ge(sub(y, x))
def comb(o, m, r):
    if not o.ge(addc(r, -1)): return False
    if "comb7" in MUT:                                                      # gap of 7 instead of 4
        if mod3(sub(r, m)) == 0 and o.ge(sub(m, r)): return True
        return mod3(sub(sub(r, m), L(1))) == 0 and o.ge(sub(r, addc(m, 7)))
    if "combtop" in MUT:                                                    # top piece starts at m+1 (no gap)
        if mod3(sub(r, m)) == 0 and o.ge(sub(m, r)): return True
        return mod3(sub(sub(r, m), L(1))) == 0 and o.ge(sub(r, addc(m, 1)))
    if mod3(sub(r, m)) == 0 and o.ge(sub(m, r)): return True
    return mod3(sub(sub(r, m), L(1))) == 0 and o.ge(sub(r, addc(m, 4)))
def oddl(o, K):                  # (2K mod (n-1)) - 1 for 0 <= K < n
    K2, q = normmod(o, K, N_)    # K mod N  (K < n = 2N+1, so the quotient is 0, 1 or 2)
    if "oddwrap" in MUT and q == -2: return addc(n_, -4)
    return addc(mul(K2, 2), -1)
def label(o, fld, i, w):
    if fld == "F":
        if o.ge(sub(sub(n_, L(1)), i)):                                    # i < n
            if "Frow" in MUT and o.ge(sub(sub(n_, L(2)), i)) and o.ge(sub(i, sub(n_, L(2)))): return addc(mul(w, 2), -2)
            return addc(mul(w, 2), -1)
        sh = 1 if "Fshift" in MUT else 2
        w2, _ = normmod(o, addc(w, sh), N_); return addc(mul(w2, 2), -2)
    K = w
    if fld == "PR":
        if "PRrange" in MUT and eq(o, K, sub(n_, L(1))): return L(-2)
        if o.ge(sub(sub(n_, L(1)), K)): return oddl(o, K)
        if eq(o, K, n_): return L(-2)
        return L(-2) if "PRspec" in MUT else L(-3)
    # PL
    if "PLrange" in MUT and eq(o, K, N_): return L(-3)
    if o.ge(sub(N_, K)):                                                    # K <= N: evenl(K)
        K2, _ = normmod(o, K, N_); return addc(mul(K2, 2), -2)
    if eq(o, K, addc(N_, 1)): return L(-1) if "PLspec" in MUT else L(-3)
    return oddl(o, sub(K, addc(N_, 2)))
def read(o, fld, base, sa, sd):
    """value of the read (a - sa, d + sd); sa, sd are linear forms (they contain n for the moves n, n+1)."""
    r, i, w = base
    r2, kJ = normmod(o, add(r, sd), n_); dJ = -kJ
    if fld == "F":
        i2 = sub(i, sa); wr = 0
        if o.ge(sub(L(-1), i2)): i2 = add(i2, h_); wr = 1                    # a - sa wraps below a multiple of h
        w2 = sub(add(addc(w, dJ), sa), mul(h_, wr)); w2, _ = normmod(o, w2, N_)
        return comb(o, label(o, "F", i2, w2), r2)
    K2, _ = normmod(o, add(addc(w, dJ), sa), h_)
    return comb(o, label(o, fld, None, K2), r2)
S1 = [L(1), L(2), n_, addc(n_, 1)]
READS = [(L(0), mul(s, -1)) for s in S1] + [(s, s) for s in S1]               # (a, d-s) and (a-s, d+s)
def rule(fld, base):
    """True iff the field value at the base cell equals [r != 0 and no read is P]."""
    def prop(o):
        r, i, w = base
        me = comb(o, label(o, fld, i, w), r)
        want = o.ge(addc(r, -1)) and not any(read(o, fld, base, sa, sd) for sa, sd in READS)
        return me == want
    return prop
def base_case(fld, rho, th):
    r = L(rho, R=3); w = L(th, Q=3); i = L(I=1) if fld == "F" else None
    cons = [L(-1, M=1), r, sub(sub(n_, L(1)), r)]
    if fld == "F": cons += [w, sub(sub(N_, L(1)), w), i, sub(sub(h_, L(1)), i)]
    else: cons += [w, sub(sub(h_, L(1)), w)]
    return (r, i, w), cons
def run_all(quiet=False):
    allok = True; tot = 0; leaves = 0; certs = 0
    for fld in ("F", "PL", "PR"):
        for rho in range(3):
            for th in range(3):
                base, cons = base_case(fld, rho, th)
                res, fails, dt = lp44.prove(rule(fld, base), cons, NV)
                tot += dt; leaves += lp44.STAT["leaves"]; certs += lp44.STAT["cert"]; allok &= res in ("OK", "empty")
                if not quiet:
                    print("case", fld, "rho", rho, "th", th, res, "leaves", lp44.STAT["leaves"], "LPs", lp44.STAT["lp"],
                          "certs", lp44.STAT["cert"], "%.1fs" % dt, flush=True)
                    for cs, wit in fails[:2]: print("   failing witness (M,R,Q,I) =", tuple(str(v) for v in wit))
    return allok, leaves, certs, tot
def sanity(nmax):
    sys.path.insert(0, os.path.join(H, "..", "t32_F1wall")); import Fform as FF; import numpy as np
    for n in range(11, nmax + 1, 6):
        M = (n - 5) // 6; N = (n - 1) // 2; h = n + 2; p = n * N; bad = cells = badr = 0
        for fld in ("F", "PL", "PR"):
            P = {"F": lambda a, d: FF.F(a, d, n), "PL": lambda a, d: FF.PL(a, d, n), "PR": lambda a, d: FF.PR(a, d, n)}[fld]
            A0 = 50 * h; D0 = 50 * n * h
            rows = range(A0, A0 + h) if fld == "F" else [A0]
            for a in rows:
                for d in range(D0, D0 + (p if fld == "F" else n * h)):
                    J, r = divmod(d, n); i = a % h
                    w = (J - i - 1) % N if fld == "F" else (J - a) % h
                    pt = (M, r // 3, w // 3, i)
                    base, cons = base_case(fld, r % 3, w % 3)
                    o = Conc(pt); assert all(o.ge(c) for c in cons)
                    me = comb(o, label(o, fld, base[1], base[2]), base[0])
                    cells += 1
                    if me != bool(P(np.array(a), np.array(d))): bad += 1
                    if not rule(fld, base)(o): badr += 1
        print("sanity n", n, "cells", cells, "evaluator != Fform:", bad, " rule failures:", badr, flush=True)
if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "all":
        ok, leaves, certs, tot = run_all()
        print("ALL OK" if ok else "SOME FAIL", "| leaves", leaves, "infeasibility certificates", certs, "| %.1fs" % tot)
    elif mode == "sanity": sanity(int(sys.argv[2]))
    elif mode == "mutate":
        # each mutation is first shown to change the field (concrete evaluator, n = 11 and 17, differing cells counted),
        # then the uniform prover must reject it
        for mu in ("comb7", "combtop", "Fshift", "Frow", "PRspec", "PRrange", "PLspec", "PLrange", "oddwrap"):
            MUT.clear(); MUT.add(mu); diff = 0
            for n in (11, 17):
                M = (n - 5) // 6; N = (n - 1) // 2; h = n + 2
                for fld in ("F", "PL", "PR"):
                    for i in (range(h) if fld == "F" else [0]):
                        for w in range(N if fld == "F" else h):
                            for r in range(n):
                                base, cons = base_case(fld, r % 3, w % 3); o = Conc((M, r // 3, w // 3, i))
                                v1 = comb(o, label(o, fld, base[1], base[2]), base[0])
                                MUT.discard(mu); v0 = comb(o, label(o, fld, base[1], base[2]), base[0]); MUT.add(mu)
                                diff += v0 != v1
            ok, leaves, _, _ = run_all(quiet=True)
            print("mutation %-8s changes %4d cells (n = 11, 17) -> %s" % (mu, diff, "ACCEPTED (bad)" if ok else "rejected"), flush=True)
