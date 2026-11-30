"""compile277.py MODE DL.pkl : compile a guessed decision list (guess277) into an lp44 evaluator and verify it with
base235's harness (its rule, zone and cases are imported unchanged; only base235.psi is replaced in this process).
Johnny Paglino, 2026-11-28.  Track T277.
 all     : the true-table rule on base235's zone J <= Z(a), rows 0..2n+1, every n = 6M+5 (72 cases)
 front   : for every n, every row 0 <= a <= 2n+1 and EVERY J >= Fs(a) (unbounded), the guessed form equals F cell by cell;
           this is what base235's hand step (RESULT.md section 2, right of the zone) needs
 sanity NMAX : the compiled evaluator at concrete points == the true X on the zone, n = 11..NMAX
The zone Z(a) and the front Fs(a) are base235's (read from its base_case); `front` checks the guess agrees with them."""
import sys, os, pickle, time
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H)
for p in ("../t271_g4_proof", "../t235_corner", "../t44_F1table", "../t32_F1wall", "../t228_round", "../t230_base"): sys.path.insert(0, os.path.join(H, p))
import numpy as np
import lp44, base235 as B5, bulk44 as B
from lp44 import add, sub, mul, addc, mod3, Conc
import guess277 as G
L = B5.L; n_ = B5.n_; h_ = B5.h_
MF = L(M=1)
DL = None
FRONT = os.environ.get("FRONT") == "1"
class NoRule(Exception): pass
def lin(o, row, a, J):
    c0, c1, c2, c3 = (int(x) for x in row)
    return add(add(addc(mul(MF, c1), c0), mul(a, c2)), mul(J, c3))
def cond_ok(o, cond, a, J):
    for ai, op, th in cond:
        b, c, t = (int(x) for x in G.ATOMS[ai])
        v = addc(add(add(mul(a, b), mul(J, c)), mul(MF, -t)), -th)
        if op == ">=": ok = o.ge(v)
        elif op == "<=": ok = o.ge(mul(addc(v, 0), -1))
        elif op == "==": ok = o.ge(v) and o.ge(mul(v, -1))
        elif op == "!=": ok = not (o.ge(v) and o.ge(mul(v, -1)))
        else: raise ValueError(op)
        if not ok: return False
    return True
def select(o, a, J):
    for cond, mdl in DL[(mod3(a), mod3(J))]:
        if cond_ok(o, cond, a, J): return mdl
    raise NoRule()
def psi(o, a, J, r):
    if B5.lt(o, a, L(0)): return False
    if B5.ge(o, a, addc(mul(n_, 2), 2)): raise AssertionError("read below row 2n+1")
    if FRONT:   # composite: base235's front Fs(a), right of it F, left of it the guess
        if B5.lt(o, a, n_): Fs = addc(a, 1)
        elif B5.eq(o, a, n_): Fs = addc(n_, -1)
        elif B5.eq(o, a, addc(n_, 1)): Fs = n_
        else: Fs = sub(a, addc(B5.N_, 2))
        if B5.ge(o, J, Fs):
            i, _ = B5.normmod(o, a, h_); return B5.Fval(o, i, J, r)
    mdl = select(o, a, J)
    if isinstance(mdl, str):
        i, _ = B5.normmod(o, a, h_); return B5.Fval(o, i, J, r)
    k, C = mdl
    for e in range(k):
        lo = lin(o, C[2 * e], a, J); hi = lin(o, C[2 * e + 1], a, J)
        if B5.ge(o, r, lo) and B5.ge(o, hi, r) and mod3(sub(r, lo)) == 0: return True
    return False
def install(path):
    global DL
    DL = pickle.load(open(path, "rb")); B5.psi = psi
PROVE = lp44.prove
if os.environ.get("PROVER") == "271":        # T271's sound integer-emptiness resolver on top of lp44 (imported unchanged)
    import lp271; PROVE = lp271.prove
ONLY = os.environ.get("ONLY", "").split(",") if os.environ.get("ONLY") else None
import resource as _res; _res.setrlimit(_res.RLIMIT_AS, (int(1.5 * 2**30), _res.RLIM_INFINITY)) if os.environ.get("MEMCAP") else None
def run_all():
    ok = True; lv = ce = 0; t0 = time.process_time(); bad = []
    for cls, al, be, rho in B5.cases():
        base, cons = B5.base_case(cls, al, be, rho)
        try: res, fails, dt = PROVE(B5.rule(*base), cons, B5.NV)
        except NoRule: res, fails = "NORULE", []
        except AssertionError as e: res, fails = "ASSERT(%s)" % str(e)[:60], []
        lv += lp44.STAT["leaves"]; ce += lp44.STAT["cert"]
        if res not in ("OK", "empty"):
            ok = False; bad.append((cls, al, be, rho, res))
            print("case %-3s %d %d %d: %s" % (cls, al, be, rho, res), flush=True)
            for f in fails[:1]: print("   failing witness (M,A,Q,R) =", tuple(str(v) for v in f[1]), f[2:], flush=True)
    print("guessed form, rule on zone:", "ALL OK" if ok else "%d cases FAIL" % len(bad), "| leaves", lv, "certs", ce,
          "| %.1fs" % (time.process_time() - t0), flush=True)
    return ok
def front():
    """for every n, row 0 <= a <= 2n+1, J >= Fs(a) (unbounded) and residue r: the compiled guess equals F (Fval)."""
    ok = True; t0 = time.process_time(); lv = 0
    for cls, al, be, rho in B5.cases():
        base, cons = B5.base_case(cls, al, be, rho)
        a, J, r = base
        cons = cons[:-1]                                   # drop J <= Z(a)
        if cls == "TOP": Fs = addc(a, 1)
        elif cls == "RN": Fs = addc(n_, -1)
        elif cls == "RS": Fs = n_
        else: Fs = sub(a, addc(B5.N_, 2))
        cons = cons + [sub(J, Fs)]
        def prop(o):
            try: v = psi(o, a, J, r)
            except NoRule: return False
            i, _ = B5.normmod(o, a, h_); return v == B5.Fval(o, i, J, r)
        if ONLY and cls + str(al) + str(be) + str(rho) not in ONLY: continue
        res, fails, dt = PROVE(prop, cons, B5.NV); lv += lp44.STAT["leaves"]
        print("front case %s %d %d %d: %s leaves %d %.1fs" % (cls, al, be, rho, res, lp44.STAT["leaves"], dt), flush=True)
        if res not in ("OK", "empty"):
            ok = False; print("   witness", [tuple(str(v) for v in f[1]) for f in fails[:1]], flush=True)
    print("front (guess == F for all J >= Fs(a)):", "ALL OK" if ok else "FAIL", "| leaves", lv, "| %.1fs" % (time.process_time() - t0))
def sanity(nmax):
    from corner235 import xcells
    for n in range(11, nmax + 1, 6):
        N = (n - 1) // 2; X = xcells(n, 2 * n + 2, n * (2 * n + 4)); cells = bad = nor = 0
        for cls, al, be, rho, pt, a, J, r in B5.zone(n):
            base, cons = B5.base_case(cls, al, be, rho); o = Conc(pt)
            try: v = psi(o, *base)
            except NoRule: nor += 1; continue
            cells += 1; bad += v != bool(X[a, n * J + r])
        print("sanity n %d zone cells %d | compiled guess != true X %d | no rule %d" % (n, cells, bad, nor), flush=True)
if __name__ == "__main__":
    install(sys.argv[2])
    m = sys.argv[1]
    if m == "all": run_all()
    elif m == "front": front()
    elif m == "sanity": sanity(int(sys.argv[3]))
