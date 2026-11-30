"""round230.py MODE : T228's Theorem B (and Lemma S) at a FIXED round k, with Lam = N(k-1)+1 imposed exactly.
Johnny Paglino, 2026-11-28.  Track T230.  Everything (evaluators, Gamma_k, reads, the lp44 engine) is round228.py's,
imported unchanged; only the constraint lists differ:
  band at round k : T228 band_cons with  Lam >= (K1-1)N + 1  replaced by  Lam = N(k-1) + 1  (two inequalities; linear in M
                    because k is a number), plus  J = Lam + i + j >= 1  (no cell at J < 0; for J >= 1 and r >= 1 no read of a
                    band cell reflects, since d - s >= nJ + 1 - (n+1) >= 0).  Cells with 0 <= J <= Lam - 6 are Theorem L's zone
                    (T228, proved at K1 = 2..5, reflection reads included), which covers the J < 1 part the cut removes
                    whenever Lam >= 7 (k >= 2 and N >= 5 give Lam >= N+1 >= 6; J = 0 needs Lam >= 6: k = 2 at N = 5 gives 6 ok).
  slack at round k: T228 slack_cons with Lam = N k + 1 (Phi_k's own round) imposed exactly.
Modes:  band K [--stop]  |  slack K  |  bandfree K1 (T228's original free-Lam run, for comparison; adds J >= 1 only)
        mutate K MUTLIST : wrong Gamma_k must be rejected at round K (each mutant runs band at round K)."""
import sys, os, time
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(H, "../t228_round"))
import round228 as R
from lp44 import add, sub, mul, addc
import lp44

def fixLam(lam):          # lam is the integer multiplier form: Lam = N*lam_mult + 1 as a linear form
    return [sub(R.LAM, lam), sub(lam, R.LAM)]
def band_cons_k(k, free=False):
    def cons(rho, iota, theta):
        r, i, j, q = R.band_forms(rho, iota, theta)
        base = [R.L(-1, M=1), addc(R.L(q=1), 1), sub(add(R.LAM, addc(R.mul(R.N_, 3), -1)), R.L(q=1))]
        if free: base.append(sub(R.LAM, addc(mul(R.N_, k - 1), 1)))
        else: base += fixLam(addc(mul(R.N_, k - 1), 1))
        J = add(add(R.LAM, i), j)
        return base + [r, sub(addc(R.n_, -1), r), i, sub(addc(R.h_, -1), i), add(j, addc(R.n_, 6)), sub(addc(mul(R.n_, 2), 5), j), addc(J, -1)]
    return cons
def slack_cons_k(k):
    def cons(rho, iota, theta):
        c = R.slack_cons(rho, iota, theta)
        c = [x for x in c if x != sub(R.LAM, addc(mul(R.N_, R.K1[0]), 1))]
        return c + fixLam(addc(mul(R.N_, k), 1))
    return cons
def run(prop, cons, cases, quiet=False, stop=False, budget=0):
    ok = True; leaves = certs = 0; tot = 0.0; bad = []
    for cs in cases:
        b = time.process_time() + budget if budget else 0
        try: res, fails, dt = lp44.prove(prop(*cs), cons(*cs), R.NV, b)
        except TimeoutError: res, fails, dt = "TIMEOUT", [], budget
        tot += dt; leaves += lp44.STAT["leaves"]; certs += lp44.STAT["cert"]; good = res in ("OK", "empty"); ok &= good
        if not quiet:
            print("case %s %s leaves %d certs %d %.2fs" % (cs, res, lp44.STAT["leaves"], lp44.STAT["cert"], dt), flush=True)
            for c_, wit in fails[:2]: print("   failing witness (M,R,I,V,q,Lam) =", tuple(str(v) for v in wit), flush=True)
        if not good:
            bad.append((cs, res))
            if stop: break
    return ok, leaves, certs, tot, bad
C27 = [(a, b, c) for a in range(3) for b in range(3) for c in range(3)]
if __name__ == "__main__":
    a = [x for x in sys.argv[1:] if not x.startswith("--")]; stop = "--stop" in sys.argv
    mode, k = a[0], int(a[1])
    if mode in ("band", "bandfree"):
        ok, lv, ce, t, bad = run(R.band_prop, band_cons_k(k, free=(mode == "bandfree")), C27, stop=stop)
        print("THEOREM B at %s k=%d (J >= 1): %s | leaves %d certificates %d | %.1fs" % ("FREE Lam >=" if mode == "bandfree" else "FIXED Lam = N(k-1)+1,", k,
              "ALL OK" if ok else "SOME FAIL %s" % bad, lv, ce, t))
    elif mode == "slack":
        ok, lv, ce, t, bad = run(R.slack_prop, slack_cons_k(k), C27)
        print("LEMMA S at Lam = Nk+1, k=%d: %s | leaves %d certificates %d | %.1fs" % (k, "ALL OK" if ok else "SOME FAIL %s" % bad, lv, ce, t))
    elif mode == "mutate":
        for mu in a[2].split(","):
            R.MUT.clear(); R.MUT.add(mu)
            cb, cc, _, _ = R.concrete(11, k)
            ok, lv, ce, t, bad = run(R.band_prop, band_cons_k(k), C27, quiet=True, stop=True, budget=40)
            R.MUT.clear()
            print("mutation %-7s at k=%d -> field changed at n=11: %d band evaluations | band %s" % (mu, k, cb, "ACCEPTED" if ok else "rejected %s" % (bad[0],)), flush=True)
