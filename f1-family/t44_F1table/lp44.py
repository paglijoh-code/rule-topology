"""lp44.py : exact linear-arithmetic case prover (the engine of m11/t36_cleanband/prove.py, generalised to NV unknowns).
A linear form is a tuple (c, a_1, ..., a_NV) meaning c + sum a_i z_i; an atom is 'L >= 0'.  The search explores the tree of
atom outcomes; a branch is dropped only when its constraint set has no rational point (exact simplex, integer pivoting,
Bland's rule), and every infeasibility verdict is re-checked by an affine-identity (Farkas) certificate, so soundness does
not rest on the pivoting code.  Every integer point of the base constraints lies in some explored leaf; in a leaf every atom
used has a fixed truth value.  The engine code (reach, Sym, search) is prove.py's, with NV a parameter."""
import time
from math import gcd
from fractions import Fraction
import sys
sys.setrecursionlimit(20000)

class Ctx:
    def __init__(self, nv): self.NV = nv
    def lin(self, c=0, **kw):
        v = [c] + [0] * self.NV
        for k, x in kw.items(): v[1 + int(k[1:])] = x      # z0=.., z1=..
        return tuple(v)
def add(a, b): return tuple(p + q for p, q in zip(a, b))
def sub(a, b): return tuple(p - q for p, q in zip(a, b))
def mul(a, k): return tuple(p * k for p in a)
def addc(a, k): return (a[0] + k,) + a[1:]
def norm(L):
    g = 0
    for v in L[1:]: g = gcd(g, abs(v))
    if g == 0: return None, L[0] >= 0
    if g > 1: L = (L[0] // g,) + tuple(v // g for v in L[1:])
    return L, None
def neg(L): return (-L[0] - 1,) + tuple(-v for v in L[1:])
def mod3(L):
    """residue mod 3 of a linear form whose unknown coefficients are all multiples of 3."""
    assert all(v % 3 == 0 for v in L[1:]), ("mod3 of a form with free residue", L)
    return L[0] % 3

class Split(Exception):
    def __init__(self, atom, wit): self.atom = atom; self.wit = wit

STAT = {"lp": 0, "piv": 0, "nodes": 0, "leaves": 0, "maxdepth": 0, "cert": 0, "bb": 0}
def reach(cons, p, f):
    NV = len(p)
    STAT["lp"] += 1
    D = 1
    for v in p: D = D * v.denominator // gcd(D, v.denominator)
    P = [int(v * D) for v in p]
    m = len(cons); nc = 2 * NV
    def row(L):
        return [-v for v in L[1:]] + [v for v in L[1:]] + [L[0] * D + sum(a * b for a, b in zip(L[1:], P))]
    T = [row(L) for L in cons]; O = row(f)
    T0 = [list(r_) for r_ in T]; O0 = list(O)
    for r_ in T: assert r_[-1] >= 0
    q = 1; nonb = list(range(nc)); bas = list(range(nc, nc + m))
    while True:
        if O[-1] >= 0:
            val = [Fraction(0)] * (nc + m)
            for i, b in enumerate(bas): val[b] = Fraction(T[i][-1], q)
            return tuple((P[l] + val[l] - val[NV + l]) / D for l in range(NV))
        js = [c for c in range(nc) if O[c] < 0]
        if not js:
            assert O[-1] < 0 and all(O[c] >= 0 for c in range(nc))
            for e in range(-1, nc):
                z = [1 if c == e else 0 for c in range(nc)]
                vals = z + [T0[i][-1] - sum(T0[i][c] * z[c] for c in range(nc)) for i in range(m)]
                g = O0[-1] - sum(O0[c] * z[c] for c in range(nc))
                assert q > 0, "pivot scale"
                assert q * g == O[-1] - sum(O[c] * vals[nonb[c]] for c in range(nc)), "certificate"
            STAT["cert"] += 1
            return None
        jc = min(js, key=lambda c: nonb[c])
        best = None
        for i in range(m):
            if T[i][jc] > 0:
                if best is None: best = i
                else:
                    lhs = T[i][-1] * T[best][jc]; rhs = T[best][-1] * T[i][jc]
                    if lhs < rhs or (lhs == rhs and bas[i] < bas[best]): best = i
        if best is None:
            th = Fraction(O[-1], O[jc])
            val = [Fraction(0)] * (nc + m); val[nonb[jc]] = th
            for i, b in enumerate(bas): val[b] = Fraction(T[i][-1], q) - Fraction(T[i][jc], q) * th
            return tuple((P[l] + val[l] - val[NV + l]) / D for l in range(NV))
        STAT["piv"] += 1
        r = best; pr = T[r]; pv = pr[jc]
        for R in T + [O]:
            if R is pr: continue
            e = R[jc]
            if e == 0:
                if pv != q:
                    for c in range(nc + 1): R[c] = R[c] * pv // q
            else:
                for c in range(nc + 1): R[c] = (R[c] * pv - e * pr[c]) // q
                R[jc] = -e
        pr[jc] = q; q = pv
        nonb[jc], bas[r] = bas[r], nonb[jc]

class Sym:
    def __init__(self, cons, known, wit): self.cons = cons; self.known = known; self.wit = wit
    def ge(self, L):
        L, triv = norm(L)
        if L is None: return triv
        k = self.known.get(L)
        if k is not None: return k
        nl = neg(L)
        k = self.known.get(nl)
        if k is not None: return not k
        v = L[0] + sum(a * b for a, b in zip(L[1:], self.wit))
        if v >= 0:
            w = reach(self.cons, self.wit, nl)
            if w is None: self.known[L] = True; return True
            raise Split(L, (self.wit, w))
        w = reach(self.cons, self.wit, L)
        if w is None: self.known[L] = False; return False
        wf = self.wit
        if v > -1:
            wf = reach(self.cons, self.wit, nl)
            if wf is None:
                self.cons = self.cons + [L]; self.wit = w; self.known[L] = True; return True
        raise Split(L, (w, wf))
class Conc:
    def __init__(self, pt): self.pt = pt
    def ge(self, L): return L[0] + sum(a * b for a, b in zip(L[1:], self.pt)) >= 0

BBMAX = 400
def search(prop, cons, known, wit, fails, depth=0, budget=0):
    STAT["nodes"] += 1; STAT["maxdepth"] = max(STAT["maxdepth"], depth)
    if budget and time.process_time() > budget: raise TimeoutError
    o = Sym(cons, known, wit)
    try: ok = prop(o)
    except Split as sp:
        L = sp.atom; wt, wf = sp.wit; cons = o.cons
        k1 = dict(known); k1[L] = True; search(prop, cons + [L], k1, wt, fails, depth + 1, budget)
        k2 = known; k2[L] = False; search(prop, cons + [neg(L)], k2, wf, fails, depth + 1, budget)
        return
    if not ok:
        # a failing leaf: the failure holds at every point of the leaf region.  If the witness is not integral, branch on a
        # fractional coordinate (z <= floor or z >= ceil; every integer point stays covered) to decide whether the region
        # has an integer point at all.  A region with no rational point after branching is dropped (certified by reach).
        cons = o.cons; wit = o.wit
        if depth > BBMAX: STAT["leaves"] += 1; fails.append((list(cons), wit)); return     # conservative: report as failing
        for l, v in enumerate(wit):
            if v.denominator != 1:
                STAT["bb"] = STAT.get("bb", 0) + 1
                fl = v.numerator // v.denominator
                lo = tuple([fl] + [(-1 if t == l else 0) for t in range(len(wit))])        # fl - z >= 0
                hi = tuple([-(fl + 1)] + [(1 if t == l else 0) for t in range(len(wit))])  # z - fl - 1 >= 0
                for extra in (lo, hi):
                    p = reach(cons, wit, extra)
                    if p is not None: search(prop, cons + [extra], dict(known), p, fails, depth + 1, budget)
                return
        STAT["leaves"] += 1; fails.append((list(cons), wit)); return
    STAT["leaves"] += 1
def initial_point(cons0, NV):
    p = tuple(Fraction(0) for _ in range(NV)); cons = []
    for L in cons0:
        if L[0] + sum(a * b for a, b in zip(L[1:], p)) < 0:
            p = reach(cons, p, L)
            if p is None: return None
        cons.append(L)
    return p
def prove(prop, cons0, NV, budget=0):
    """returns ('OK'|'empty'|'FAIL(k)', fails, seconds)."""
    for key in STAT: STAT[key] = 0
    fails = []; t0 = time.process_time()
    tight = []
    for L0 in cons0:                                   # integer tightening (floor), valid on integer points
        Lt, triv = norm(L0)
        if Lt is None:
            if not triv: return "empty", fails, 0.0     # a false constant constraint
        else: tight.append(Lt)
    cons0 = tight
    p = initial_point(cons0, NV)
    if p is None: return "empty", fails, 0.0
    search(prop, list(cons0), {}, p, fails, 0, (t0 + budget) if budget else 0)
    return ("OK" if not fails else "FAIL(%d)" % len(fails)), fails, time.process_time() - t0
