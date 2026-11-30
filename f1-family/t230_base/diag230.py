"""diag230.py MODE : LEMMA D (the diagonal lemma), uniformly in n = 6M+5, M >= 1.  Johnny Paglino, 2026-11-28.  Track T230.
Statement.  Let Y(a, d) = F(a, d) (T32 closed form, phase 0) for a >= 0 and Y = 0 for a < 0 (cells beyond the diagonal d > u
are empty in the true table).  Then at every cell with 0 <= a < h and d >= n + 1 (no reflected read), Y satisfies the bulk rule
  Y(a, d) = [n !| d] and no s in {1,2,n,n+1} with Y(a, d-s) or Y(a-s, d+s).
For a >= h no read leaves a >= 0, so with T44 Theorem 1 Y solves the rule at every cell with d >= n+1.
Proof engine: T44's bulk44.py evaluator and lp44, imported unchanged; the only change is the read of a row a - s < 0, which is
False.  With a = i in [0, h) (i = a mod h), a - s < 0 is exactly bulk44's wrap test i - s < 0 (wr = 1).
Modes:  prove | concrete NLIST (numpy check against Fform, rows 0..h-1, d in [n+1, n+1+3p)) | mutate"""
import sys, os, time
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(H, "../t44_F1table"))
import bulk44 as B, lp44
from lp44 import add, sub, mul, addc
MUT = set()
_read = B.read
def read_diag(o, fld, base, sa, sd):
    r, i, w = base
    lim = L1 if "off1" in MUT else B.L(0)
    if o.ge(sub(sub(lim, L1), sub(i, sa))):                 # a - sa < lim  (lim = 0: the row is beyond the diagonal)
        if "nozero" not in MUT: return False
    return _read(o, fld, base, sa, sd)
L1 = B.L(1)
def prove():
    B.read = read_diag
    ok = True; lv = ce = 0; t = 0.0
    for rho in range(3):
        for th in range(3):
            base, cons = B.base_case("F", rho, th)
            res, fails, dt = lp44.prove(B.rule("F", base), cons, B.NV)
            t += dt; lv += lp44.STAT["leaves"]; ce += lp44.STAT["cert"]; ok &= res in ("OK", "empty")
            if res not in ("OK", "empty"): print("  case", rho, th, res, [tuple(str(v) for v in w) for c, w in fails[:2]], flush=True)
    B.read = _read
    return ok, lv, ce, t
def concrete(n, zero_from=0):
    sys.path.insert(0, os.path.join(H, "../t32_F1wall")); import Fform, numpy as np
    N = (n - 1) // 2; h = n + 2; p = n * N
    d = np.arange(n + 1, n + 1 + 3 * p)
    def Y(a, dd):
        if a < zero_from: return np.zeros(dd.shape, bool)
        return Fform.F(np.full(dd.shape, a), dd, n).astype(bool)
    bad = 0
    for a in range(h):
        z = np.zeros(d.shape, bool)
        for s in (1, 2, n, n + 1): z |= Y(a, d - s) | Y(a - s, d + s)
        want = (d % n != 0) & ~z
        bad += int((want != Y(a, d)).sum())
    return bad, h * len(d)
if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "prove":
        ok, lv, ce, t = prove()
        print("LEMMA D (diagonal): %s | leaves %d certificates %d | %.1fs" % ("ALL OK" if ok else "SOME FAIL", lv, ce, t))
    elif mode == "concrete":
        for n in map(int, sys.argv[2].split(",")):
            b, c = concrete(n); b1, _ = concrete(n, 1)
            print("n=%d rows 0..h-1: Y (zero beyond diagonal) rule failures %d of %d cells | control, zero from row 1: %d" % (n, b, c, b1), flush=True)
    elif mode == "mutate":
        for mu in ("off1",):
            MUT.clear(); MUT.add(mu); ok, lv, ce, t = prove(); MUT.clear()
            print("mutation %s -> %s" % (mu, "ACCEPTED" if ok else "rejected"))
