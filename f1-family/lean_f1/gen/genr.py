"""genr.py FAMILY [stats|one|all|only=NAME] [-j N] : emit the reflective Lean proof of one lp44 case family
(F1/Gen3/<Fam>/...).  Run from the repo root:  nice .venv/bin/python -I m11/lean_f1/gen/genr.py B44 all

Generic version of gen235r.py.  For every case of the family's Python `all` mode the generator
  * runs lp44's own case split (lp44.search with the tree recorded; same Sym, same branching),
  * re-runs the family's own Python `prop` at every leaf against a recording oracle (class Ev) that answers each
    non-constant `o.ge(L)` with a Farkas certificate from the leaf's hypotheses (the Python code is not mirrored: the
    exact query sequence of `prop` is what the Lean transcription F1/Fam/<Fam>.lean must reproduce),
  * refines leaves the oracle cannot decide (extra split on the normalised atom), and leaves where prop is False
    (rationally or integrally empty regions: emptiness certificate, Chvatal-Gomory cuts, or branch-and-bound),
  * emits the split tree and one certificate stream per leaf, checked by `F1.G.checkTree` (F1/G/Prog.lean).
Nothing here is trusted: a wrong or missing certificate, or a query order different from the Lean program, only makes
the kernel check fail."""
import sys, os, time
from fractions import Fraction
from math import gcd
H_ = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.join(H_, "..", "..")
sys.path.insert(0, os.path.join(ROOT, "t44_F1table"))
import lp44
from lp44 import Sym, Split, neg

NV = 4                          # set by the family
def isconst(x): return all(p == 0 for p in x[1:])
def add(x, y): return tuple(p + q for p, q in zip(x, y))
def negL(x): return (-x[0] - 1,) + tuple(-p for p in x[1:])
def norm(L):
    g = 0
    for v in L[1:]: g = gcd(g, abs(v))
    if g <= 1: return L
    return (L[0] // g,) + tuple(v // g for v in L[1:])

# ---------------------------------------------------------------- exact LP: certificate for 0 <= L from H
BIG = Fraction(10 ** 9)
def lp_rows(L, H, rows, cost):
    """min sum lam_i cost_i s.t. sum_i lam_i H_i[1..rows] = L[1..rows], lam >= 0 (phase 1 by BIG / unit artificials).
    Returns lam or None (infeasible) or 'unbounded'."""
    m = len(H)
    A = [[Fraction(H[i][j + 1]) for i in range(m)] for j in range(rows)]
    b = [Fraction(L[j + 1]) for j in range(rows)]
    for j in range(rows):
        if b[j] < 0: A[j] = [-x for x in A[j]]; b[j] = -b[j]
    ncol = m + rows
    T = [A[j] + [Fraction(1 if k == j else 0) for k in range(rows)] + [b[j]] for j in range(rows)]
    basis = [m + j for j in range(rows)]
    for it in range(5000):
        red = [cost[col] - sum(cost[basis[j]] * T[j][col] for j in range(rows)) for col in range(ncol)]
        ent = next((col for col in range(ncol) if red[col] < 0), None)
        if ent is None: break
        best = None
        for j in range(rows):
            if T[j][ent] > 0:
                ratio = T[j][-1] / T[j][ent]
                if best is None or ratio < best[0] or (ratio == best[0] and basis[j] < basis[best[1]]): best = (ratio, j)
        if best is None: return "unbounded"
        j = best[1]; pv = T[j][ent]; T[j] = [x / pv for x in T[j]]
        for k in range(rows):
            if k != j and T[k][ent] != 0:
                f = T[k][ent]; T[k] = [x - f * y for x, y in zip(T[k], T[j])]
        basis[j] = ent
    else: raise AssertionError("simplex iteration limit")
    lam = [Fraction(0)] * ncol
    for j in range(rows): lam[basis[j]] = T[j][-1]
    if any(lam[m + j] != 0 for j in range(rows)): return None
    return lam[:m]

def lp_cert(L, H):
    """max mu s.t. L = sum lam_i H_i + mu, lam >= 0.  (mu, lam) or None or 'unbounded'."""
    r = lp_rows(L, H, NV, [Fraction(h[0]) for h in H] + [BIG] * NV)
    if r is None or r == "unbounded": return r
    return Fraction(L[0]) - sum(l * H[i][0] for i, l in enumerate(r)), r

def to_cert(L, H, lam, mu):
    """integer certificate (k, {index: coeff}) for (k+1) L - sum lam_i H_i = mu' >= -k"""
    D = 1
    for l in lam: D = D * l.denominator // gcd(D, l.denominator)
    D = D * mu.denominator // gcd(D, mu.denominator)
    k = D - 1; lamI = {i: int(l * D) for i, l in enumerate(lam) if l != 0}
    mu2 = (k + 1) * L[0] - sum(c * H[i][0] for i, c in lamI.items())
    for j in range(1, NV + 1): assert (k + 1) * L[j] - sum(c * H[i][j] for i, c in lamI.items()) == 0
    assert mu2 >= -k, (L, mu2, k)
    return k, lamI

STAT = {"lp": 0, "single": 0, "cache": 0, "pre": 0, "entries": 0}
CACHE = {}
def prove(L, Hset):
    """certificate (k, {Lin: coeff}) for 0 <= L on the integer points of Hset, or None"""
    for k, lam in CACHE.get(L, ()):
        if all(h in Hset for h in lam): STAT["cache"] += 1; return k, lam
    best = None                                       # single hypothesis: L = t h + mu, t > 0
    for h in Hset:
        if isconst(h): continue
        j0 = next(j for j in range(1, NV + 1) if h[j] != 0)
        if L[j0] == 0 or (L[j0] > 0) != (h[j0] > 0): continue
        t = Fraction(L[j0], h[j0])
        if all(L[j] == t * h[j] for j in range(1, NV + 1)):
            mu = L[0] - t * h[0]
            if mu > -1 and (best is None or mu > best[0]): best = (mu, h, t)
    if best is not None:
        mu, h, t = best; STAT["single"] += 1
        k, lamI = to_cert(L, [h], [t], mu); res = (k, {h: lamI[0]})
        CACHE.setdefault(L, []).append(res); return res
    STAT["lp"] += 1
    Hl = [h for h in Hset if not isconst(h)]
    r = lp_cert(L, Hl)
    if r is None: return None
    if r == "unbounded": raise AssertionError("empty region")
    mu, lam = r
    if mu <= -1: return None
    k, lamI = to_cert(L, Hl, lam, mu); res = (k, {Hl[i]: c for i, c in lamI.items()})
    CACHE.setdefault(L, []).append(res); return res

class Undecided(Exception): pass

class Ev:
    """recording oracle: the family's prop calls o.ge(L); H in Lean order (index 0 = head)"""
    def __init__(self, H):
        self.H0 = list(H); self.Hset = set(H); self.pre = []; self.ent = []
    def derive(self, L):
        c = prove(L, self.Hset)
        if c is None: return False
        self.pre.append((L, c)); self.Hset.add(L); STAT["pre"] += 1; return True
    def ge(self, L):
        if isconst(L): return L[0] >= 0
        for target, val in ((L, True), (negL(L), False)):
            c = prove(target, self.Hset)
            if c is not None: self.ent.append((val, target, c)); return val
        for target, val in ((L, True), (negL(L), False)):
            Ln = norm(target)
            if Ln != target and self.derive(Ln):
                c = prove(target, self.Hset); assert c is not None
                self.ent.append((val, target, c)); return val
        raise Undecided(L)

def empty_cert(H):
    """(0, {Lin: coeff}) with sum lam_i H_i == -D identically: a certificate for 0 <= -1"""
    global NV
    Hp = [(0,) + h for h in H]; Lp = (0, -1) + (0,) * NV
    NV += 1
    try: lam = lp_rows(Lp, Hp, NV, [Fraction(0)] * len(Hp) + [Fraction(1)] * NV)
    finally: NV -= 1
    assert lam is not None and lam != "unbounded"
    D = 1
    for l in lam: D = D * l.denominator // gcd(D, l.denominator)
    lamI = {}
    for i, l in enumerate(lam):
        if l != 0: lamI[H[i]] = lamI.get(H[i], 0) + int(l * D)
    for j in range(NV + 1): assert sum(c * h[j] for h, c in lamI.items()) == (-D if j == 0 else 0)
    return 0, lamI

ESTAT = {"extra_split": 0, "bb_split": 0, "empty": 0, "cut_empty": 0, "leaves": 0}
def rat_empty(H): return lp44.initial_point(list(reversed(H)), NV) is None

def cuts(H, rounds=3):
    """rank-1 Chvatal-Gomory cuts from sums of pairs of hypotheses: derived facts making the region rationally empty"""
    Hs = list(H); have = set(H); pre = []
    for _ in range(rounds):
        new = []
        for i in range(len(Hs)):
            for j in range(i, len(Hs)):
                s = add(Hs[i], Hs[j]) if i != j else Hs[i]
                if isconst(s): continue
                ns = norm(s)
                if ns == s or ns in have: continue
                g = 0
                for x in s[1:]: g = gcd(g, abs(x))
                if s[0] % g == 0: continue
                new.append(ns); have.add(ns)
        if not new: return None
        for ns in new:
            pre.append(ns); Hs = [ns] + Hs
            if rat_empty(Hs): return pre
    return None

def build(H, prop, depth=0):
    """refine a region H (Lean order) until every leaf evaluates to True or is empty; returns a tree
    ('leaf', ev) | ('empty', pre, Hfull, cert) | ('split', L, t_true, t_false)"""
    assert depth < 60, H
    if rat_empty(H):
        ESTAT["empty"] += 1; return ("empty", [], H, empty_cert(H))
    ev = Ev(H)
    try:
        ok = prop(ev)
    except Undecided as u:
        L = norm(u.args[0]); ESTAT["extra_split"] += 1
    else:
        if ok is True: ESTAT["leaves"] += 1; return ("leaf", ev)
        assert ok is False, ok
        pre = cuts(H)
        if pre is not None:
            ESTAT["cut_empty"] += 1
            Hf = list(reversed(pre)) + H
            return ("empty", pre, Hf, empty_cert(Hf))
        p = lp44.initial_point(list(reversed(H)), NV)
        l = next(l for l, v in enumerate(p) if v.denominator != 1)
        fl = p[l].numerator // p[l].denominator
        L = tuple([fl] + [(-1 if t == l else 0) for t in range(NV)]); ESTAT["bb_split"] += 1
    return ("split", L, build([L] + H, prop, depth + 1), build([negL(L)] + H, prop, depth + 1))

def tsearch(prop, cons, known, wit):
    """lp44.search with the tree recorded (failing leaves are left to build: bb / emptiness)"""
    o = Sym(cons, known, wit)
    try: ok = prop(o)
    except Split as sp:
        L = sp.atom; wt, wf = sp.wit; cons = o.cons
        k1 = dict(known); k1[L] = True; t1 = tsearch(prop, cons + [L], k1, wt)
        k2 = known; k2[L] = False; t2 = tsearch(prop, cons + [neg(L)], k2, wf)
        return ("split", L, t1, t2)
    return ("leaf", None)

def refine(t, H, prop):
    if t[0] == "leaf": return build(H, prop)
    L = t[1]
    return ("split", L, refine(t[2], [L] + H, prop), refine(t[3], [negL(L)] + H, prop))

def nleaves(t): return 1 if t[0] != "split" else nleaves(t[2]) + nleaves(t[3])
def walk(t):
    if t[0] == "split": yield from walk(t[2]); yield from walk(t[3])
    else: yield t

def lean_H(cons):
    """Lean's (cons c).map tightL: lp44's norm, constants kept"""
    return [norm(L) for L in cons]

def case_tree(prop, cons):
    """lp44.prove's search (tightened cons, constants dropped), then refinement on the Lean hypothesis list"""
    tight = []
    for L in cons:
        if isconst(L):
            if L[0] < 0: tight = None; break
        else: tight.append(norm(L))
    H0 = lean_H(cons)
    if tight is None: return build(H0, prop)
    p = lp44.initial_point(tight, NV)
    if p is None: return build(H0, prop)
    t = tsearch(prop, list(tight), {}, p)
    return refine(t, H0, prop)

# ---------------------------------------------------------------- emission (stream format of F1/G/Lin.lean, Prog.lean)
B = 1 << 16
CUT = 24                        # leaves per kernel check
FILE_LEAVES = 1200              # leaves per generated file (bounds a module's build time and memory)

def pad(L): return tuple(L) + (0,) * (7 - len(L))
def zz(x): return 2 * x if x >= 0 else -2 * x - 1
def lin_digits(L): return [zz(x) for x in pad(L)]
def cert_digits(cert, Hl):
    k, lam = cert
    d = [k, len(lam)]
    for h, c in lam.items(): d += [Hl.index(h), c]
    return d
def to_nat(ds):
    for x in ds: assert 0 <= x < B, ds
    v = 0
    for x in reversed(ds): v = v * B + x
    return v

def leaf_stream(x):
    """the natural number read by F1.G.leafOK for the leaf x of build()"""
    if x[0] == "leaf":
        ev = x[1]; Hl = list(ev.H0); pre = ev.pre
        ds = [len(pre)]
        for L, cert in pre:
            ds += lin_digits(L) + cert_digits(cert, Hl); Hl = [L] + Hl
        ds.append(1)
        for val, target, cert in ev.ent: ds += [1 if val else 0] + cert_digits(cert, Hl)
        STAT["entries"] += len(ev.ent)
        return to_nat(ds)
    _, pre, Hf, cert = x
    Hl = Hf[len(pre):]; ds = [len(pre)]
    for L in pre:
        c = prove(L, set(Hl)); assert c is not None
        ds += lin_digits(L) + cert_digits(c, Hl); Hl = [L] + Hl
    assert Hl == Hf
    ds.append(0); ds += cert_digits(cert, Hl)
    return to_nat(ds)

def llit(L): return "⟨%d, %d, %d, %d, %d, %d, %d⟩" % pad(L)
def tree_lean(t, ind):
    if t[0] != "split": return "Tree.leaf 0x%x" % leaf_stream(t)
    return "Tree.split %s\n%s(%s)\n%s(%s)" % (llit(t[1]), ind + "  ", tree_lean(t[2], ind + "  "), ind + "  ",
                                               tree_lean(t[3], ind + "  "))

# ---------------------------------------------------------------- families
def fam_B44():
    sys.path.insert(0, os.path.join(ROOT, "t44_F1table")); import bulk44
    out = []
    for fld in ("F", "PL", "PR"):
        for rho in range(3):
            for th in range(3):
                base, cons = bulk44.base_case(fld, rho, th)
                out.append(("%s_%d_%d" % (fld, rho, th), bulk44.rule(fld, base), cons,
                            "(⟨.%s, %d, %d⟩ : Case)" % (fld, rho, th)))
    return dict(NV=bulk44.NV, lean="B44", cases=out)

def fam_Top235():
    sys.path.insert(0, os.path.join(ROOT, "t235_corner")); import top235
    out = []
    for amax in ("n", "n+1"):
        for rho in range(3):
            for th in range(3):
                base, cons = top235.base_case(rho, th, amax)
                out.append(("%s_%d_%d" % ("n" if amax == "n" else "n1", rho, th), top235.rule(base), cons,
                            "(⟨%d, %d, %s⟩ : Case)" % (rho, th, "false" if amax == "n" else "true")))
    return dict(NV=4, lean="Top235", cases=out)

def fam_Base235():
    sys.path.insert(0, os.path.join(ROOT, "t235_corner")); import base235
    out = []
    for cls, al, be, rho in base235.cases():
        base, cons = base235.base_case(cls, al, be, rho)
        out.append(("%s_%d_%d_%d" % (cls, al, be, rho), base235.rule(*base), cons,
                    "(⟨.%s, %d, %d, %d⟩ : Case)" % (cls, al, be, rho)))
    return dict(NV=4, lean="Base235", cases=out)

def fam_B238():
    sys.path.insert(0, os.path.join(ROOT, "t238_band1")); sys.path.insert(0, os.path.join(ROOT, "t235_corner")); import base238
    out = []
    for cls, al, be, rho in base238.cases():
        base, cons = base238.base_case(cls, al, be, rho)
        out.append(("%s_%d_%d_%d" % (cls, al, be, rho), base238.rule(*base), cons,
                    "(⟨.%s, %d, %d, %d⟩ : Case)" % (cls, al, be, rho)))
    return dict(NV=4, lean="B238", cases=out)

def fam_B239():
    for d in ("t239_band", "t238_band1", "t235_corner"): sys.path.insert(0, os.path.join(ROOT, d))
    import base239
    out = []
    for cls, al, be, rho in base239.cases():
        base, cons = base239.base_case(cls, al, be, rho)
        out.append(("%s_%d_%d_%d" % (cls, al, be, rho), base239.rule(*base), cons,
                    "(⟨.%s, %d, %d, %d⟩ : Case)" % (cls, al, be, rho)))
    return dict(NV=4, lean="B239", cases=out)

def fam_B241():
    sys.path.insert(0, os.path.join(ROOT, "t241_period")); import base241
    out = []
    for c in base241.cases():
        base, cons = base241.base_case(*c)
        out.append(("c_%d_%d_%d_%d" % c, base241.rule(*base), cons, "(⟨%d, %d, %d, %d⟩ : Case)" % c))
    return dict(NV=5, lean="B241", cases=out)

def fam_EraA240():
    sys.path.insert(0, os.path.join(ROOT, "t240_shift")); import eraA240 as E
    out = [("%s_%d_%d_%d" % c, E.rule(*E.base_case(*c)[0]), E.base_case(*c)[1], "(⟨.%s, %d, %d, %d⟩ : Case)" % c)
           for c in E.cases()]
    return dict(NV=5, lean="EraA240", cases=out)

def _eraU(right):
    sys.path.insert(0, os.path.join(ROOT, "t240_shift")); import eraU240 as E
    E.RIGHT[0] = right
    out = [("%s_%d_%d_%d_%d" % c, E.rule(*E.base_case(*c)[0]), E.base_case(*c)[1], "(⟨.%s, %d, %d, %d, %d⟩ : Case)" % c)
           for c in E.cases()]
    E.RIGHT[0] = False
    return out
def fam_EraU240(): return dict(NV=5, lean="EraU240", cases=_eraU(False))
def fam_EraU240R(): return dict(NV=5, lean="EraU240R", src="EraU240", cons="consR", allc="allCasesR", cases=_eraU(True))

def _r228(kind):
    for d in ("t44_F1table", "t223_lattice", "t228_round"): sys.path.insert(0, os.path.join(ROOT, d))
    import round228 as R
    cs = [(a, b, c) for a in range(3) for b in range(3) for c in range(3)] if kind != "line" else [(a, b) for a in range(3) for b in range(3)]
    P = {"band": (R.band_prop, R.band_cons), "line": (R.line_prop, R.line_cons), "slack": (R.slack_prop, R.slack_cons)}[kind]
    ty = "Int × Int" if kind == "line" else "Int × Int × Int"
    return [("_".join(map(str, c)), P[0](*c), P[1](*c), "((%s) : %s)" % (", ".join(map(str, c)), ty)) for c in cs]
def fam_R228B(): return dict(NV=6, lean="R228B", src="Round228", rule="ruleBand", cons="consBand", allc="allCasesBand", cases=_r228("band"))
def fam_R228L(): return dict(NV=6, lean="R228L", src="Round228", rule="ruleLine", cons="consLine", allc="allCasesLine", cases=_r228("line"))
def fam_R228S(): return dict(NV=6, lean="R228S", src="Round228", rule="ruleSlack", cons="consSlack", allc="allCasesSlack", cases=_r228("slack"))

def _e2path():
    for d in ("t44_F1table", "t240_shift", "t241_period", "t243_era2"): sys.path.insert(0, os.path.join(ROOT, d))
    import era2_243 as E; return E
def _e2fam(fam):
    E = _e2path(); out = []
    for c in E.cases(fam):
        base, cons = E.base_case(fam, *c)
        out.append(("%s_%d_%d_%d_%d" % ((fam,) + c), E.rule(*base), cons, "(⟨.%s, %d, %d, %d, %d⟩ : Case)" % ((fam,) + c)))
    return dict(NV=5, lean="E2" + fam, src="Era2243", allc="allCases" + fam, cases=out)
def _e2right(lo, hi, slo, shi, c3):
    """era2_243.right(lo, hi, slo, shi, name, c): the same cases, cons and prop as the Python loop"""
    E = _e2path(); L, sub, addc, mul, n_, N_ = E.L, E.sub, E.addc, E.mul, E.n_, E.N_; out = []
    for al in range(6):
        for be in range(3):
            for rho in range(6):
                for sg in range(3):
                    i = L(al, A=6); J = L(be, Q=3); r = L(rho, R=6); s = L(sg, T=3)
                    cons = [L(-1, M=1), i, sub(addc(n_, 1), i), sub(J, addc(mul(N_, lo), c3)),
                            sub(addc(mul(N_, hi[0]), hi[1]), J), r, sub(addc(n_, -1), r), addc(s, -slo), sub(addc(N_, shi), s)]
                    prop = lambda o, s=s, i=i, J=J, r=r: E.form(o, s, i, J, r) == E.Fval(o, i, J, r)
                    out.append(("%d_%d_%d_%d" % (al, be, rho, sg), prop, cons, "(⟨%d, %d, %d, %d⟩ : RCase)" % (al, be, rho, sg)))
    return out
def fam_E2G(): return _e2fam("G")
def fam_E2Z(): return _e2fam("Z")
def fam_E2E(): return _e2fam("E")
def fam_E2K(): return _e2fam("K")
def fam_E2Rt(): return dict(NV=5, lean="E2Rt", src="Era2243", rule="ruleRt", cons="consRt", allc="allCasesRt", cases=_e2right(4, (5, 6), -1, 1, 3))
def fam_E2Fr(): return dict(NV=5, lean="E2Fr", src="Era2243", rule="ruleFr", cons="consFr", allc="allCasesFr", cases=_e2right(4, (4, 2), 0, 0, 1))

def _end242(mode):
    for d in ("t44_F1table", "t240_shift", "t242_end"): sys.path.insert(0, os.path.join(ROOT, d))
    import end242 as E
    E.MODE[0] = mode; f = E.cmp if mode == "compare" else E.rule
    out = [("%s_%d_%d_%d_%d" % c, f(*E.base_case(*c)[0]), E.base_case(*c)[1], "(⟨.%s, %d, %d, %d, %d⟩ : Case)" % c)
           for c in E.cases()]
    E.MODE[0] = "zone"
    return out
def fam_End242Z(): return dict(NV=5, lean="End242Z", src="End242", cases=_end242("zone"))
def fam_End242R(): return dict(NV=5, lean="End242R", src="End242", cons="consR", allc="allCasesR", cases=_end242("right"))
def fam_End242C(): return dict(NV=5, lean="End242C", src="End242", rule="ruleC", cons="consC", allc="allCasesC", cases=_end242("compare"))
def fam_Yeq245():
    for d in ("t44_F1table", "t240_shift", "t242_end", "t223_lattice", "t228_round", "t245_yeq"): sys.path.insert(0, os.path.join(ROOT, d))
    import yeq245 as Y, end242 as E
    out = [("%s_%d_%d_%d_%d" % c, Y.ycmp(*Y.base_case(*c)[0]), Y.base_case(*c)[1], "(⟨.%s, %d, %d, %d, %d⟩ : Case)" % c)
           for c in E.cases()]
    return dict(NV=5, lean="Yeq245", cases=out)

FAMS = {"End242Z": fam_End242Z, "End242R": fam_End242R, "End242C": fam_End242C, "Yeq245": fam_Yeq245, "EraA240": fam_EraA240, "E2G": fam_E2G, "E2Z": fam_E2Z, "E2E": fam_E2E, "E2K": fam_E2K, "E2Rt": fam_E2Rt, "E2Fr": fam_E2Fr, "EraU240": fam_EraU240, "EraU240R": fam_EraU240R,
        "R228B": fam_R228B, "R228L": fam_R228L, "R228S": fam_R228S, "B44": fam_B44, "Top235": fam_Top235, "Base235": fam_Base235, "B238": fam_B238, "B239": fam_B239, "B241": fam_B241}

# ---------------------------------------------------------------- driver
def case_work(args):
    """worker: build the refined tree of one case and render its Lean pieces"""
    famname, idx = args
    fam = FAMS[famname](); global NV; NV = fam["NV"]
    R_, C_ = fam.get("rule", "rule"), fam.get("cons", "cons")
    name, prop, cons, lc = fam["cases"][idx]
    t0 = time.process_time()
    T = case_tree(prop, cons)
    pieces = []; k = [0]
    def cut(T, path):
        if nleaves(T) <= CUT:
            cn = "%s_%d" % (name, k[0]); k[0] += 1
            Hs = "".join("%s :: " % x for x in path) + "(%s %s).map tightL" % (C_, lc)
            body = ("noncomputable def T_%s : Tree :=\n  %s\n\n" % (cn, tree_lean(T, "  ")) +
                    "theorem chk_%s : checkTree (%s %s) (%s) T_%s = true := by decide +kernel\n" % (cn, R_, lc, Hs, cn))
            pieces.append((nleaves(T), body))
            return "checkTree_sound (%s %s) _ _ chk_%s" % (R_, lc, cn)
        L = T[1]
        return "split_sound (%s %s) %s\n    (%s)\n    (%s)" % (R_, lc, llit(L), cut(T[2], [llit(L)] + path),
                                                              cut(T[3], ["(Lin.neg1 %s)" % llit(L)] + path))
    pf = cut(T, [])
    thm = ("theorem case_%s : Holds (%s %s) (%s %s) :=\n  holds_of_tight _ _\n    (%s)\n" % (name, R_, lc, C_, lc, pf))
    return name, nleaves(T), pieces, thm, time.process_time() - t0, dict(ESTAT), dict(STAT)

def emit(famname, mode, jobs):
    import shutil
    fam = FAMS[famname](); global NV; NV = fam["NV"]; lean = fam["lean"]; src = fam.get("src", lean)
    R_, C_, A_ = fam.get("rule", "rule"), fam.get("cons", "cons"), fam.get("allc", "allCases")
    idxs = list(range(len(fam["cases"])))
    if mode == "one": idxs = idxs[:1]
    elif mode.startswith("only="): idxs = [i for i in idxs if fam["cases"][i][0] == mode[5:]]
    OUT = os.path.join(H_, "..", "F1", "Gen3", lean)
    if os.path.isdir(OUT): shutil.rmtree(OUT)
    os.makedirs(OUT)
    head = ("-- generated by gen/genr.py %s: reflective kernel checks for %s's cases\n"
            "import F1.Fam.%s\nset_option linter.unusedVariables false\nset_option maxRecDepth 100000\n"
            "namespace F1.Gen3.%s\nopen F1.G F1.Fam.%s\n\n" % (famname, famname, src, lean, src))
    files = []; cur = []; curn = [0]; thms = []; t0 = time.time(); tot = 0; cpu = 0.0
    def flush():
        if not cur: return
        nm = "K%03d" % len(files); files.append(nm)
        with open(os.path.join(OUT, nm + ".lean"), "w") as f:
            f.write(head); f.write("\n".join(cur)); f.write("\nend F1.Gen3.%s\n" % lean)
        cur.clear(); curn[0] = 0
    if jobs > 1:
        from multiprocessing import Pool
        pool = Pool(jobs); it = pool.imap(case_work, [(famname, i) for i in idxs])
    else: it = map(case_work, [(famname, i) for i in idxs])
    for name, nl, pieces, thm, dt, es, st in it:
        tot += nl; cpu += dt
        for n, body in pieces:
            if curn[0] + n > FILE_LEAVES: flush()
            cur.append(body); curn[0] += n
        thms.append((name, thm))
        print(name, "leaves", nl, "cpu %.0fs" % dt, "wall %.0fs" % (time.time() - t0), flush=True)
    flush()
    lines = ["-- generated by gen/genr.py %s: the case theorems and the family theorem" % famname]
    lines += ["import F1.Gen3.%s.%s" % (lean, nm) for nm in files]
    lines += ["set_option linter.unusedVariables false", "set_option maxRecDepth 100000",
              "namespace F1.Gen3.%s" % lean, "open F1.G F1.Fam.%s" % src, ""]
    lines += [t for _, t in thms]
    if mode == "all":
        lc = [fam["cases"][i][3] for i in idxs]
        lines.append("theorem cases_eq : %s = [%s] := rfl\n" % (A_, ", ".join(lc)))
        pf = "forall_mem_nil' _"
        for i in reversed(idxs): pf = "forall_mem_cons' case_%s (%s)" % (fam["cases"][i][0], pf)
        lines.append("/-- the family theorem: every case of the Python `all` mode holds -/\n"
                     "theorem all : ∀ c ∈ %s, Holds (%s c) (%s c) := by\n  rw [cases_eq]\n  exact %s\n" % (A_, R_, C_, pf))
    lines.append("end F1.Gen3.%s" % lean)
    with open(os.path.join(OUT, "Cases.lean"), "w") as f: f.write("\n".join(lines) + "\n")
    print("family %s mode %s: cases %d leaves %d files %d gen-cpu %.0fs wall %.0fs" %
          (famname, mode, len(idxs), tot, len(files), cpu, time.time() - t0), flush=True)

if __name__ == "__main__":
    famname = sys.argv[1]; mode = sys.argv[2] if len(sys.argv) > 2 else "all"
    jobs = int(sys.argv[sys.argv.index("-j") + 1]) if "-j" in sys.argv else 1
    emit(famname, mode, jobs)
