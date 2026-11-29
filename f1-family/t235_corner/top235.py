"""top235.py MODE : (TOP) of T234 for EVERY n = 5 (mod 6), n >= 11, with T44's exact prover (lp44) and bulk44's F evaluator.
Johnny Paglino, 2026-11-28.  Track T235.

(TOP): for 0 <= a <= n and every d far from d = 0 (d >= n+1, so no reflection read and d - s >= 0), F with the rows a < 0
replaced by 0 satisfies the table rule:
    F(a,d) = [n !| d] and not OR_s F(a, d-s) and not OR_{s in S, s <= a} F(a-s, d+s),   S = {1, 2, n, n+1}.
Coordinates are bulk44's: unknowns (M, R, Q, I), n = 6M+5, r = 3R+rho, w = (J-i-1) mod N = 3Q+th, i = a mod h = I.
Here a = i itself (0 <= a <= n < h), so a read (a-s, d+s) with i - s < 0 is a row a - s < 0 and reads 0 (instead of
bulk44's periodic wrap).  Top cases rho x th (9).
 top235.py all        : prove the 9 cases (rows 0 <= a <= n; also rows a = n+1 for the record: there nothing is dropped)
 top235.py sanity NMAX: the evaluator at concrete points vs Fform and vs a direct numpy rule check, n = 11..NMAX
 top235.py mutate     : wrong statements must be rejected"""
import sys, os
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(H, "../t44_F1table"))
import lp44, bulk44 as B
from lp44 import add, sub, mul, addc, Conc
L = B.L; n_ = B.n_; S1 = B.S1
MUT = set()
AMAX = "n"                                   # rows 0..n (set to "n+1" to include row n+1)

def read_top(o, base, sa, sd):
    r, i, w = base
    if o.ge(sub(L(-1), sub(i, sa))):           # i - sa < 0 : the row a - s < 0
        return "one" in MUT                     # mutant: dropped reads read 1
    return B.read(o, "F", base, sa, sd)
def rule(base):
    def prop(o):
        r, i, w = base
        me = B.comb(o, B.label(o, "F", i, w), r)
        reads = [(L(0), mul(s, -1)) for s in S1]
        vert = [(s, s) for s in S1 if not ("drop1" in MUT and s == L(1))]
        live = any(B.read(o, "F", base, sa, sd) for sa, sd in reads) or any(read_top(o, base, sa, sd) for sa, sd in vert)
        want = o.ge(addc(r, -1)) and not live
        return me == want
    return prop
def base_case(rho, th, amax):
    r = L(rho, R=3); w = L(th, Q=3); i = L(I=1)
    top = n_ if amax == "n" else addc(n_, 1)
    cons = [L(-1, M=1), r, sub(sub(n_, L(1)), r), w, sub(sub(B.N_, L(1)), w), i, sub(top, i)]
    return (r, i, w), cons
def run_all(amax="n", quiet=False):
    ok = True; leaves = certs = 0; tot = 0.0
    for rho in range(3):
        for th in range(3):
            base, cons = base_case(rho, th, amax)
            res, fails, dt = lp44.prove(rule(base), cons, B.NV)
            ok &= res in ("OK", "empty"); leaves += lp44.STAT["leaves"]; certs += lp44.STAT["cert"]; tot += dt
            if not quiet:
                print("case rho %d th %d rows 0..%s: %s leaves %d certs %d %.1fs" % (rho, th, amax, res, lp44.STAT["leaves"],
                      lp44.STAT["cert"], dt), flush=True)
                for cs, wit in fails[:2]: print("   failing witness (M,R,Q,I) =", tuple(str(v) for v in wit))
    return ok, leaves, certs, tot
def sanity(nmax):
    sys.path.insert(0, os.path.join(H, "../t32_F1wall")); import Fform as FF; import numpy as np
    for n in range(11, nmax + 1, 6):
        M = (n - 5) // 6; N = (n - 1) // 2; p = n * N; S = (1, 2, n, n + 1)
        bad = badr = badd = cells = 0
        D0 = 10 * p
        for a in range(0, n + 1):
            d = np.arange(D0, D0 + p); A = np.full(p, a)
            live = np.zeros(p, bool)
            for s in S:
                live |= FF.F(A, d - s, n).astype(bool)
                if s <= a: live |= FF.F(A - s, d + s, n).astype(bool)
            direct = FF.F(A, d, n).astype(bool) == ((d % n != 0) & ~live)
            for k in range(p):
                dd = D0 + k; J, r = divmod(dd, n); w = (J - a - 1) % N
                base, cons = base_case(r % 3, w % 3, "n"); o = Conc((M, r // 3, w // 3, a))
                assert all(o.ge(c) for c in cons)
                me = B.comb(o, B.label(o, "F", base[1], base[2]), base[0]); cells += 1
                bad += me != bool(FF.F(np.array(a), np.array(dd), n))
                pr = rule(base)(o); badr += not pr; badd += pr != bool(direct[k])
        print("sanity n %d cells %d | evaluator != Fform %d | rule failures %d | prover-rule != direct numpy rule %d"
              % (n, cells, bad, badr, badd), flush=True)
if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "all":
        ok, lv, ce, t = run_all("n")
        print("(TOP) rows 0..n:", "ALL OK" if ok else "SOME FAIL", "| leaves", lv, "certificates", ce, "| %.1fs" % t, flush=True)
        ok2, lv, ce, t = run_all("n+1", quiet=True)
        print("(TOP) rows 0..n+1:", "ALL OK" if ok2 else "SOME FAIL", "| leaves", lv, "certificates", ce, "| %.1fs" % t)
    elif mode == "sanity": sanity(int(sys.argv[2]))
    elif mode == "mutate":
        def conc_fail(ns=(11, 17)):
            c = 0
            for n in ns:
                M = (n - 5) // 6; N = (n - 1) // 2
                for a in range(n + 1):
                    for w in range(N):
                        for r in range(n):
                            base, cons = base_case(r % 3, w % 3, "n"); c += not rule(base)(Conc((M, r // 3, w // 3, a)))
            return c
        for mu in ("one", "drop1"):
            MUT.clear(); MUT.add(mu); cf = conc_fail(); ok, lv, _, _ = run_all("n", quiet=True); MUT.clear()
            print("mutation %-12s concrete failing cells (n = 11, 17) %4d -> %s" % (mu, cf, "ACCEPTED" if ok else "rejected"), flush=True)
        for mu in ("Frow", "Fshift", "comb7", "combtop"):
            B.MUT.clear(); B.MUT.add(mu); cf = conc_fail(); ok, lv, _, _ = run_all("n", quiet=True); B.MUT.clear()
            print("mutation bulk44.%-6s concrete failing cells (n = 11, 17) %4d -> %s" % (mu, cf, "ACCEPTED" if ok else "rejected"), flush=True)
