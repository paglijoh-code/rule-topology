"""farkas231.py KIND EVERY [CASES] [--k1=K] : re-derive, with an independent exact solver, a sample of the infeasibility verdicts
that lp44 issues while proving T228's theorems.  Johnny Paglino, 2026-11-28.  Track T231 (referee of T228).

lp44.reach(cons, p, f) returns None when {L >= 0 for L in cons} and {f >= 0} have no common rational point; lp44 checks its own
Farkas identity internally.  Here every EVERY-th such verdict is recorded and re-proved from scratch:
  find y >= 0 (one entry per form, the last for f) with  sum_i y_i * coef(L_i) = 0  (all NV unknown coefficients)  and
  sum_i y_i * const(L_i) = -1,
by a phase-1 simplex in Fractions written here (Bland's rule; no code shared with lp44), then the identity is re-checked
exactly.  Such a y proves infeasibility over the rationals for EVERY value of the unknowns (M included, i.e. for every
n = 6M+5 with M >= 1 when M >= 1 is among the forms): sum y_i L_i(z) = -1 < 0 while each L_i(z) >= 0 would force >= 0.
KIND in band, line, slack (round228's theorems); CASES optional comma list of case indices to run (default all).
Run (repo root): nice .venv/bin/python -I m11/t231_ref228/farkas231.py slack 1
                 nice .venv/bin/python -I m11/t231_ref228/farkas231.py line 5 --k1=5
                 nice .venv/bin/python -I m11/t231_ref228/farkas231.py band 25 0,5,13,22,26 --k1=4"""
import sys, os, time
from fractions import Fraction as Fr
HD = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HD, "..", "t228_round"))
args = [x for x in sys.argv[1:] if not x.startswith("--")]
k1 = [int(x[5:]) for x in sys.argv[1:] if x.startswith("--k1=")]
import round228, lp44

REC = []; CNT = [0]
EVERY = int(args[1])
_reach = lp44.reach
def reach_rec(cons, p, f):
    w = _reach(cons, p, f)
    if w is None:
        CNT[0] += 1
        if CNT[0] % EVERY == 0: REC.append((tuple(tuple(L) for L in cons), tuple(f)))
    return w
lp44.reach = reach_rec

def farkas(forms):
    """forms: list of integer tuples (c, a_1..a_NV).  Returns y (list of Fractions >= 0) or None (no certificate)."""
    m = len(forms); nv = len(forms[0]) - 1
    # equalities: rows t = 1..nv : sum_i y_i a_i[t] = 0 ;  row 0 : sum_i y_i c_i = -1  ->  multiply by -1: sum -c_i y_i = 1
    rows = [[Fr(L[t]) for L in forms] + [Fr(0)] for t in range(1, nv + 1)] + [[Fr(-L[0]) for L in forms] + [Fr(1)]]
    for R in rows:
        if R[-1] < 0: R[:] = [-x for x in R]
    E = len(rows)
    # tableau with artificials a_e (columns m..m+E-1); basis = artificials; minimise sum of artificials
    T = [R[:-1] + [Fr(1) if c == e else Fr(0) for c in range(E)] + [R[-1]] for e, R in enumerate(rows)]
    basis = [m + e for e in range(E)]; ncol = m + E
    obj = [Fr(0)] * (ncol + 1)
    for R in T:
        for c in range(ncol + 1): obj[c] -= R[c] if c < m or c == ncol else 0
    # obj holds reduced costs of the phase-1 objective for non-artificial columns, obj[-1] = -sum(rhs)
    for _ in range(10000):
        enter = next((c for c in range(m) if obj[c] < 0), None)
        if enter is None: break
        best = None
        for r_, R in enumerate(T):
            if R[enter] > 0:
                ratio = R[-1] / R[enter]
                if best is None or ratio < best[0] or (ratio == best[0] and basis[r_] < basis[best[1]]): best = (ratio, r_)
        if best is None: return None                    # unbounded phase 1 cannot happen; be safe
        r_ = best[1]; pv = T[r_][enter]
        T[r_] = [x / pv for x in T[r_]]
        for r2, R in enumerate(T):
            if r2 != r_ and R[enter] != 0:
                fct = R[enter]; T[r2] = [x - fct * y for x, y in zip(R, T[r_])]
        fct = obj[enter]; obj = [x - fct * y for x, y in zip(obj, T[r_])]
        basis[r_] = enter
    if obj[-1] != 0: return None                        # phase-1 optimum > 0: no certificate exists
    y = [Fr(0)] * m
    for r_, b in enumerate(basis):
        if b < m: y[b] = T[r_][-1]
    return y

def verify(forms, y):
    if any(v < 0 for v in y): return False
    nv = len(forms[0]) - 1
    if any(sum(v * L[t] for v, L in zip(y, forms)) != 0 for t in range(1, nv + 1)): return False
    return sum(v * L[0] for v, L in zip(y, forms)) < 0

if __name__ == "__main__":
    kind = args[0]
    if k1: round228.K1[0] = k1[0]
    cases = [(a, b, c) for a in range(3) for b in range(3) for c in range(3)] if kind != "line" else [(a, b) for a in range(3) for b in range(3)]
    if len(args) > 2: cases = [cases[int(x)] for x in args[2].split(",")]
    P = {"band": (round228.band_prop, round228.band_cons), "line": (round228.line_prop, round228.line_cons),
         "slack": (round228.slack_prop, round228.slack_cons)}[kind]
    t0 = time.process_time(); results = []
    for cs in cases:
        res, fails, dt = lp44.prove(P[0](*cs), P[1](*cs), round228.NV)
        results.append((cs, res))
    tp = time.process_time() - t0
    ok = bad = 0; mbound = 0; maxden = 1; ctl = 0
    for cons, f in REC:
        forms = list(cons) + [f]
        y = farkas(forms)
        if y is not None and verify(forms, y): ok += 1; maxden = max([maxden] + [v.denominator for v in y])
        else: bad += 1
        mbound += any(L == (-1, 1, 0, 0, 0, 0, 0) for L in cons)
        ctl += farkas(list(cons)) is not None and verify(list(cons), farkas(list(cons)))   # control: cons alone is feasible
    print("%s K1=%d cases %s: lp44 %s | infeasibility verdicts %d, sampled every %d: %d | independent Farkas certificate found and "
          "verified exactly: %d, NOT reproduced: %d | samples whose constraints contain M >= 1 (the only bound on n): %d | max multiplier denominator %d | "
          "control (certificate wrongly found for cons without f, must be 0): %d | lp44 %.1fs, total cpu %.1fs" % (kind, round228.K1[0], [c for c, _ in results], sorted(set(r for _, r in results)), CNT[0], EVERY,
                                           len(REC), ok, bad, mbound, maxden, ctl, tp, time.process_time() - t0), flush=True)
