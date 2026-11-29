"""gen235r.py [stats|one|tenth|all] : emit the REFLECTIVE Lean proof of T235 Theorem P's zone part (F1/Gen2/...).
Run from the repo root: nice .venv/bin/python -I m11/lean_f1/gen/gen235r.py all

Same case split as gen235.py (tree235: lp44's search with the tree recorded).  For every case the generator emits
  * the base constraints H0 (a list of linear forms, `F1.R.Lin`) and the split tree (`F1.R.Tree`: split atoms L, leaves),
  * for every leaf one natural number: a stream of Farkas certificates, consumed by the Lean checker `F1.R.checkTree`
    (F1/Reflect/Check.lean) while it evaluates the rule for Psi symbolically (F1/Reflect/Sym.lean, a transcription of
    F1/Defs.lean on linear forms).
Nothing here is trusted: every certificate is re-checked by the kernel, the coverage of the split tree (L >= 0 or L <= -1)
and the meaning of the symbolic evaluator are theorems (F1/Reflect/Sound.lean).  A wrong or missing certificate only makes
`decide` fail.

The evaluator below (class Ev) mirrors the Lean symbolic evaluator call by call: the Lean side consumes one certificate per
non-constant comparison, in evaluation order, so the order matters (a mismatch is caught by the kernel check, not unsound).
Certificate for 0 <= L from hypotheses H (all 0 <= h):  (k+1) L - sum lam_i H[i] = mu (a constant) with mu >= -k, lam_i >= 0
(Nat), which gives L > -1, so L >= 0 on integers.  A leaf may first derive extra facts (the preamble), each with such a
certificate from H and the earlier ones (this is where integer rounding of normalised atoms enters, as in lp44.Sym)."""
import sys, os, time
from fractions import Fraction
from math import gcd
H_ = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H_)
import tree235, base235, lp44

# ---------------------------------------------------------------- linear forms (c, M, A, Q, R)
def C(k): return (k, 0, 0, 0, 0)
def add(x, y): return tuple(p + q for p, q in zip(x, y))
def sub(x, y): return tuple(p - q for p, q in zip(x, y))
def sm(k, x): return tuple(k * p for p in x)
def addc(x, k): return (x[0] + k,) + x[1:]
def negL(x): return (-x[0] - 1,) + tuple(-p for p in x[1:])
def isconst(x): return all(p == 0 for p in x[1:])
NL = (5, 6, 0, 0, 0)            # n = 6M + 5
BL = (2, 3, 0, 0, 0)            # N = (n - 1) / 2

# ---------------------------------------------------------------- exact LP: best certificate for 0 <= L from H
BIG = Fraction(10 ** 9)
def lp_cert(L, H):
    """max mu s.t. L = sum lam_i H_i + mu (affine identity), lam >= 0.  Returns (mu, lam) or None (L not in the cone)."""
    m = len(H); rows = 4
    # columns: lam_0..lam_{m-1}, art_0..art_3 ; constraints sum_i lam_i H_i[j+1] = L[j+1]
    A = [[Fraction(H[i][j + 1]) for i in range(m)] for j in range(rows)]
    b = [Fraction(L[j + 1]) for j in range(rows)]
    for j in range(rows):
        if b[j] < 0: A[j] = [-x for x in A[j]]; b[j] = -b[j]
    ncol = m + rows
    T = [A[j] + [Fraction(1 if k == j else 0) for k in range(rows)] + [b[j]] for j in range(rows)]
    cost = [Fraction(H[i][0]) for i in range(m)] + [BIG] * rows     # minimise sum lam_i c_i (+ BIG * artificials)
    basis = [m + j for j in range(rows)]
    for it in range(1000):
        # reduced costs
        red = []
        for col in range(ncol):
            z = sum(cost[basis[j]] * T[j][col] for j in range(rows))
            red.append(cost[col] - z)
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
    lam = [Fraction(0)] * ncol
    for j in range(rows): lam[basis[j]] = T[j][-1]
    if any(lam[m + j] != 0 for j in range(rows)): return None
    lam = lam[:m]
    mu = Fraction(L[0]) - sum(l * H[i][0] for i, l in enumerate(lam))
    return mu, lam

def to_cert(L, H, lam, mu):
    """integer certificate (k, {index: coeff}) for (k+1) L - sum lam_i H_i = mu' >= -k"""
    D = 1
    for l in lam: D = D * l.denominator // gcd(D, l.denominator)
    D = D * mu.denominator // gcd(D, mu.denominator)
    k = D - 1; lamI = {i: int(l * D) for i, l in enumerate(lam) if l != 0}
    mu2 = (k + 1) * L[0] - sum(c * H[i][0] for i, c in lamI.items())
    for j in range(1, 5): assert (k + 1) * L[j] - sum(c * H[i][j] for i, c in lamI.items()) == 0
    assert mu2 >= -k, (L, mu2, k)
    return k, lamI

STAT = {"lp": 0, "single": 0, "cache": 0, "pre": 0, "entries": 0}
CACHE = {}
def prove(L, H, Hset):
    """certificate (k, {Lin: coeff}) for 0 <= L on the integer points of H, or None"""
    for k, lam in CACHE.get(L, ()):
        if all(h in Hset for h in lam): STAT["cache"] += 1; return k, lam
    # single hypothesis: L = t h + mu, t > 0
    best = None
    for h in Hset:
        j0 = next(j for j in range(1, 5) if h[j] != 0) if not isconst(h) else None
        if j0 is None or L[j0] == 0 or (L[j0] > 0) != (h[j0] > 0): continue
        t = Fraction(L[j0], h[j0])
        if all(L[j] == t * h[j] for j in range(1, 5)):
            mu = L[0] - t * h[0]
            if mu > -1 and (best is None or mu > best[0]): best = (mu, h, t)
    if best is not None:
        mu, h, t = best; STAT["single"] += 1
        k, lamI = to_cert(L, [h], [t], mu); res = (k, {h: lamI[0]})
        CACHE.setdefault(L, []).append(res); return res
    STAT["lp"] += 1
    Hl = list(Hset)
    r = lp_cert(L, Hl)
    if r is None: return None
    if r == "unbounded": raise AssertionError("empty region")
    mu, lam = r
    if mu <= -1: return None
    k, lamI = to_cert(L, Hl, lam, mu); res = (k, {Hl[i]: c for i, c in lamI.items()})
    CACHE.setdefault(L, []).append(res); return res

def norm(L):
    g = 0
    for v in L[1:]: g = gcd(g, abs(v))
    if g <= 1: return L
    return (L[0] // g,) + tuple(v // g for v in L[1:])

class Undecided(Exception): pass

class Ev:
    """symbolic evaluator; mirrors F1/Reflect/Sym.lean.  H: hypotheses (Lean order: index 0 = head)."""
    def __init__(self, H):
        self.H0 = list(H); self.Hset = set(H); self.pre = []; self.ent = []
    def derive(self, L):
        c = prove(L, None, self.Hset)
        if c is None: return False
        self.pre.append((L, c)); self.Hset.add(L); STAT["pre"] += 1; return True
    def dec(self, L):
        """0 <= L ?"""
        if isconst(L): return L[0] >= 0
        for target, val in ((L, True), (negL(L), False)):
            c = prove(target, None, self.Hset)
            if c is not None: self.ent.append((val, target, c)); return val
        for target, val in ((L, True), (negL(L), False)):
            Ln = norm(target)
            if Ln != target and self.derive(Ln):
                c = prove(target, None, self.Hset); assert c is not None
                self.ent.append((val, target, c)); return val
        raise Undecided(L)
    # comparisons
    def le(self, x, y): return self.dec(sub(y, x))
    def lt(self, x, y): return self.dec(addc(sub(y, x), -1))
    def eq(self, x, y): return self.le(x, y) and self.le(y, x)
    def mod3(self, x, k):
        if not all(p % 3 == 0 for p in x[1:]): raise AssertionError(("mod3 of a free residue", x))
        return x[0] % 3 == k
    # Defs
    def nmod(self, x, b):
        if self.lt(x, sm(-2, b)): return add(x, sm(3, b))
        if self.lt(x, sm(-1, b)): return add(x, sm(2, b))
        if self.lt(x, C(0)): return add(x, b)
        if self.lt(x, b): return x
        for k in range(2, 7):
            if self.lt(x, sm(k, b)): return sub(x, sm(k - 1, b))
        return sub(x, sm(6, b))
    def comb(self, m, r):
        if self.lt(r, C(1)): return False
        if self.mod3(sub(r, m), 0) and self.le(r, m): return True
        if self.mod3(addc(sub(r, m), -1), 0) and self.le(addc(m, 4), r): return True
        return False
    def Fb(self, i, J, r):
        if self.lt(i, NL): return self.comb(addc(sm(2, self.nmod(addc(sub(J, i), -1), BL)), -1), r)
        if self.eq(i, NL): return self.comb(addc(sm(2, self.nmod(J, BL)), -2), r)
        return self.comb(addc(sm(2, self.nmod(addc(J, -1), BL)), -2), r)
    def G(self, a):
        if self.eq(a, NL): return C(-3)
        c = -1 if self.mod3(a, 0) else (-2 if self.mod3(a, 1) else 0)
        return addc(sub(NL, a), c)
    def front(self, a): return addc(a, 1) if self.lt(a, NL) else addc(NL, -1)
    def top(self, a, J, r):
        if self.le(self.front(a), J): return self.Fb(a, J, r)
        g = add(self.G(a), sm(2, J))
        if self.le(g, addc(NL, -4)): return self.comb(g, r)
        t = sub(a, J)
        if self.eq(t, C(0)): return self.comb(C(-3), r)
        if self.mod3(t, 1): return self.comb(C(-2), r)
        if self.mod3(t, 2): return self.comb(C(-1), r)
        return self.comb(addc(NL, -4), r)
    def psi(self, a, J, r):
        n = NL
        if self.lt(a, C(0)): return False
        if self.le(addc(sm(2, n), 2), a): return False
        if self.le(a, n): return self.top(a, J, r)
        if self.eq(a, addc(n, 1)):
            if self.eq(J, C(0)): return False
            if self.le(J, BL):
                if self.eq(r, addc(sm(2, J), -1)): return True
                if self.eq(r, addc(n, -1)) and self.mod3(J, 1): return True
                return False
            if self.le(J, addc(n, -1)):
                mu = sub(sm(2, J), n)
                if self.le(C(1), r) and self.le(r, mu) and self.mod3(sub(r, mu), 0): return True
                if self.le(addc(n, -2), r) and self.le(addc(mu, 4), r) and self.mod3(addc(sub(r, mu), -1), 0): return True
                return False
            return self.Fb(addc(n, 1), J, r)
        if self.eq(J, addc(sub(a, BL), -4)):
            if self.eq(r, addc(n, -3)): return False
            return self.comb(C(-2), r)
        if self.eq(J, addc(sub(a, BL), -3)): return self.comb(C(-3), r)
        if self.eq(a, addc(n, 2)) and self.mod3(J, 1) and self.le(C(1), J) and self.le(J, addc(BL, -4)) \
                and self.eq(r, addc(n, -2)):
            return False
        return self.top(sub(a, addc(n, 2)), J, r)
    def cell(self, a, J, r):
        n = NL
        if self.lt(r, sm(-1, n)):
            if self.eq(add(r, sm(2, n)), C(0)): return False
            return self.psi(a, addc(J, -2), add(r, sm(2, n)))
        if self.lt(r, C(0)):
            if self.eq(add(r, n), C(0)): return False
            return self.psi(a, addc(J, -1), add(r, n))
        if self.lt(r, n):
            if self.eq(r, C(0)): return False
            return self.psi(a, J, r)
        if self.lt(r, sm(2, n)):
            if self.eq(sub(r, n), C(0)): return False
            return self.psi(a, addc(J, 1), sub(r, n))
        if self.eq(sub(r, sm(2, n)), C(0)): return False
        return self.psi(a, addc(J, 2), sub(r, sm(2, n)))
    def rdS(self, a, J, r, s):
        if self.eq(J, C(0)) and self.lt(r, s): return self.cell(sub(add(a, r), s), C(0), sub(s, r))
        return self.cell(a, J, sub(r, s))
    def rdU(self, a, J, r, s): return self.cell(sub(a, s), J, add(r, s))
    def live(self, a, J, r):
        for s in (C(1), C(2), NL, addc(NL, 1)):
            if self.rdS(a, J, r, s): return True
            if self.rdU(a, J, r, s): return True
        return False
    def rule(self, a, J, r):
        p = self.psi(a, J, r)
        q = (not self.live(a, J, r)) if self.le(C(1), r) else False
        return p == q

def empty_cert(H):
    """(k, {Lin: coeff}) with sum lam_i H_i == -1 identically (rationally empty region), as a certificate for 0 <= -1"""
    m = len(H)
    # feasibility: sum lam_i H_i[j] = target_j (j = 0..4), lam >= 0 ; reuse lp_cert on 5 rows by a shifted encoding:
    # treat the constant as a fifth unknown coefficient: H'_i = (0, c_i, M_i, A_i, Q_i, R_i), L' = (0, -1, 0, 0, 0, 0)
    Hp = [(0,) + h for h in H]; Lp = (0, -1, 0, 0, 0, 0)
    r = lp_cert5(Lp, Hp)
    assert r is not None and r != "unbounded"
    mu, lam = r
    D = 1
    for l in lam: D = D * l.denominator // gcd(D, l.denominator)
    lamI = {H[i]: int(l * D) for i, l in enumerate(lam) if l != 0}
    for j in range(5): assert sum(c * h[j] for h, c in lamI.items()) == (-D if j == 0 else 0)
    return 0, lamI

def lp_cert5(L, H):
    """lp_cert over 5 unknown coefficients (used for emptiness certificates)"""
    m = len(H); rows = 5
    A = [[Fraction(H[i][j + 1]) for i in range(m)] for j in range(rows)]
    b = [Fraction(L[j + 1]) for j in range(rows)]
    for j in range(rows):
        if b[j] < 0: A[j] = [-x for x in A[j]]; b[j] = -b[j]
    ncol = m + rows
    T = [A[j] + [Fraction(1 if k == j else 0) for k in range(rows)] + [b[j]] for j in range(rows)]
    cost = [Fraction(0)] * m + [Fraction(1)] * rows
    basis = [m + j for j in range(rows)]
    for it in range(2000):
        red = [cost[col] - sum(cost[basis[j]] * T[j][col] for j in range(rows)) for col in range(ncol)]
        ent = next((col for col in range(ncol) if red[col] < 0), None)
        if ent is None: break
        best = None
        for j in range(rows):
            if T[j][ent] > 0:
                ratio = T[j][-1] / T[j][ent]
                if best is None or ratio < best[0] or (ratio == best[0] and basis[j] < basis[best[1]]): best = (ratio, j)
        j = best[1]; pv = T[j][ent]; T[j] = [x / pv for x in T[j]]
        for k in range(rows):
            if k != j and T[k][ent] != 0:
                f = T[k][ent]; T[k] = [x - f * y for x, y in zip(T[k], T[j])]
        basis[j] = ent
    lam = [Fraction(0)] * ncol
    for j in range(rows): lam[basis[j]] = T[j][-1]
    if any(lam[m + j] != 0 for j in range(rows)): return None
    return Fraction(0), lam[:m]

ESTAT = {"extra_split": 0, "bb_split": 0, "empty": 0, "cut_empty": 0, "leaves": 0}
def rat_empty(H): return lp44.initial_point(list(reversed(H)), 4) is None

def cuts(H, rounds=3):
    """rank-1 Chvatal-Gomory cuts from sums of pairs of hypotheses; returns the list of derived facts (Lean order of
    derivation) making the region rationally empty, or None"""
    Hs = list(H); have = set(H); pre = []
    for _ in range(rounds):
        new = []
        for i in range(len(Hs)):
            for j in range(i, len(Hs)):
                s = add(Hs[i], Hs[j]) if i != j else Hs[i]
                if isconst(s): continue
                ns = norm(s)
                if ns == s or ns in have: continue
                g = next(abs(x) for x in s[1:] if x) ; g = 0
                for x in s[1:]: g = gcd(g, abs(x))
                if s[0] % g == 0: continue          # no rounding gain
                new.append(ns); have.add(ns)
        if not new: return None
        for ns in new:
            pre.append(ns); Hs = [ns] + Hs
            if rat_empty(Hs): return pre
    return None

def build(H, a, J, r, depth=0):
    """refine a leaf region H (Lean order) until every leaf evaluates; returns a tree
    ('leaf', ev) | ('empty', pre, cert) | ('split', L, t_true, t_false)"""
    assert depth < 40, H
    if rat_empty(H):
        ESTAT["empty"] += 1; return ("empty", [], H, empty_cert(H))
    ev = Ev(H)
    try:
        ok = ev.rule(a, J, r)
    except Undecided as u:
        L = norm(u.args[0]); ESTAT["extra_split"] += 1
    else:
        if ok: ESTAT["leaves"] += 1; return ("leaf", ev)
        pre = cuts(H)                                   # the region has no integer point
        if pre is not None:
            ESTAT["cut_empty"] += 1
            return ("empty", pre, list(reversed(pre)) + H, empty_cert(list(reversed(pre)) + H))
        p = lp44.initial_point(list(reversed(H)), 4)
        l = next(l for l, v in enumerate(p) if v.denominator != 1)
        fl = p[l].numerator // p[l].denominator
        L = tuple([fl] + [(-1 if t == l else 0) for t in range(4)]); ESTAT["bb_split"] += 1
    return ("split", L, build([L] + H, a, J, r, depth + 1), build([negL(L)] + H, a, J, r, depth + 1))

def refine(t, H, a, J, r):
    if t[0] == "leaf": return build(H, a, J, r)
    L = t[1]
    return ("split", L, refine(t[2], [L] + H, a, J, r), refine(t[3], [negL(L)] + H, a, J, r))

def nleaves(t): return 1 if t[0] != "split" else nleaves(t[2]) + nleaves(t[3])
def walk(t):
    if t[0] == "split": yield from walk(t[2]); yield from walk(t[3])
    else: yield t

def tight(cons):
    """lp44's integer tightening of the base constraints (the Lean case theorem derives them by omega)"""
    out = []
    for L in cons:
        Ln = norm(L)
        if not isconst(Ln) and Ln not in out: out.append(Ln)
    return out

def stats():
    t0 = time.time(); ne = []; npre = []; nlam = []
    for c in base235.cases():
        base, cons, t = tree235.case_tree(*c)
        if t is None: continue
        a, J, r = base
        T = refine(t, tight(cons), a, J, r)
        for x in walk(T):
            if x[0] == "leaf":
                ev = x[1]; ne.append(len(ev.ent)); npre.append(len(ev.pre)); nlam += [len(e[2][1]) for e in ev.ent]
        print(c, tree235.nleaves(t), nleaves(T), "%.0fs" % (time.time() - t0), ESTAT, flush=True)
    nl = len(ne)
    print("leaves", nl, "entries/leaf avg %.1f max %d" % (sum(ne) / nl, max(ne)), "pre avg %.2f max %d" % (sum(npre) / nl, max(npre)),
          "lam/entry avg %.2f max %d" % (sum(nlam) / len(nlam), max(nlam)), STAT, ESTAT)

# ---------------------------------------------------------------- emission (stream format of F1/Reflect/Lin.lean, Sym.lean)
B = 1 << 16
GROUP = 9                       # cases per generated file
CUT = 24                        # leaves per kernel check (bounds the kernel cache)
OUT = os.path.join(H_, "..", "F1", "Gen2")

def zz(x): return 2 * x if x >= 0 else -2 * x - 1
def lin_digits(L): return [zz(x) for x in L]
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
    """the natural number read by F1.R.leafOK for the leaf x of build()"""
    if x[0] == "leaf":
        ev = x[1]; H0 = list(ev.H0); pre = ev.pre
        ds = [len(pre)]; Hl = H0
        for L, cert in pre:
            ds += lin_digits(L) + cert_digits(cert, Hl); Hl = [L] + Hl
        ds.append(1)
        for val, target, cert in ev.ent: ds += [1 if val else 0] + cert_digits(cert, Hl)
        STAT["entries"] += len(ev.ent)
        return to_nat(ds)
    _, pre, Hf, cert = x
    H0 = Hf[len(pre):]; Hl = H0; ds = [len(pre)]
    for L in pre:
        c = prove(L, None, set(Hl)); assert c is not None
        ds += lin_digits(L) + cert_digits(c, Hl); Hl = [L] + Hl
    assert Hl == Hf
    ds.append(0); ds += cert_digits(cert, Hl)
    return to_nat(ds)

def llit(L): return "⟨%d, %d, %d, %d, %d⟩" % L
def tree_lean(t, ind):
    if t[0] != "split": return "Tree.leaf 0x%x" % leaf_stream(t)
    return "Tree.split %s\n%s(%s)\n%s(%s)" % (llit(t[1]), ind + "  ", tree_lean(t[2], ind + "  "), ind + "  ",
                                               tree_lean(t[3], ind + "  "))

def lin(L):
    c, *k = L; s = [str(c)]
    for v, nm in zip(k, "MAQR"):
        if v: s.append("%d * %s" % (v, nm))
    return "(" + " + ".join(s) + ")"
def cname(c): return "%s_%d_%d_%d" % c

def emit(mode):
    import shutil, gen235
    cs = list(base235.cases())
    if mode == "one": cs = cs[:1]
    elif mode == "tenth": cs = cs[::10]
    elif mode.startswith("only="): cs = [c for c in cs if cname(c) == mode[5:]]
    if os.path.isdir(OUT): shutil.rmtree(OUT)
    os.makedirs(OUT)
    t0 = time.time(); data = []; files = []; cur = []; nleaf = 0
    def flush():
        if not cur: return
        nm = "C%02d" % len(files); files.append(nm)
        with open(os.path.join(OUT, nm + ".lean"), "w") as f:
            f.write("-- generated by gen/gen235r.py: reflective proofs of base235's cases (T235 Theorem P, zone)\n"
                    "import F1.Reflect.Sound\nset_option linter.unusedVariables false\nnamespace F1.Gen2\nopen F1.R\n\n")
            f.write("\n".join(cur)); f.write("\nend F1.Gen2\n")
        cur.clear()
    for c in cs:
        base, cons, t = tree235.case_tree(*c)
        data.append((c, base, cons, t, None))
        a, J, r = base; nm = cname(c)
        hs = " ".join("(h%d : 0 ≤ %s)" % (j, lin(L)) for j, L in enumerate(cons))
        stmt = "theorem case_%s (M A Q R : Int) %s :\n    ruleB (5 + 6 * M) %s %s %s :=" % (nm, hs, lin(a), lin(J), lin(r))
        if t is None:
            cur.append(stmt + " by\n  exfalso; omega\n"); continue
        H0 = tight(cons)
        T = refine(t, H0, a, J, r); nleaf += nleaves(T)
        sat = "".join("sat_cons (by simp only [Lin.eval]; omega) <| " for _ in H0) + "sat_nil _"
        cur.append("noncomputable def a_%s : Lin := %s\nnoncomputable def J_%s : Lin := %s\nnoncomputable def r_%s : Lin := %s\n"
                   % (nm, llit(a), nm, llit(J), nm, llit(r)))
        cur.append("noncomputable def H_%s : List Lin :=\n  [%s]\n" % (nm, ",\n   ".join(llit(L) for L in H0)))
        abc = "a_%s J_%s r_%s" % (nm, nm, nm); k = [0]
        def cut(T, path):
            """proof term for  forall v, Sat (path ++ H) v -> rule; one kernel check per subtree of <= CUT leaves"""
            if nleaves(T) <= CUT:
                cn = "%s_%d" % (nm, k[0]); k[0] += 1
                Hs = "".join("%s :: " % x for x in path) + "H_" + nm
                cur.append("noncomputable def T_%s : Tree :=\n  %s\n" % (cn, tree_lean(T, "  ")))
                cur.append("theorem chk_%s : checkTree %s (%s) T_%s = true := by decide +kernel\n" % (cn, abc, Hs, cn))
                return "checkTree_sound %s _ _ chk_%s" % (abc, cn)
            L = T[1]
            return "split_sound %s %s\n    (%s)\n    (%s)" % (abc, llit(L), cut(T[2], [llit(L)] + path),
                                                          cut(T[3], ["(Lin.neg1 %s)" % llit(L)] + path))
        pf = cut(T, [])
        cur.append(stmt + "\n  case_of_sound %s _ (%s)\n    M A Q R _ _ _ (by simp only [a_%s, Lin.eval]; omega)\n"
                   "    (by simp only [J_%s, Lin.eval]; omega) (by simp only [r_%s, Lin.eval]; omega)\n    (%s)\n"
                   % (abc, pf, nm, nm, nm, sat))
        if len([x for x in cur if x.startswith("theorem case_")]) >= GROUP: flush()
        print(c, "leaves", nleaves(T), "%.0fs" % (time.time() - t0), flush=True)
    flush()
    lines = ["-- generated by gen/gen235r.py: the zone theorem from the 72 (or selected) reflective case theorems"]
    lines += ["import F1.Gen2.%s" % nm for nm in files]
    lines += ["set_option linter.unusedVariables false", "namespace F1.Gen2", ""]
    if mode == "all": lines += gen235.zone_lines(data)
    lines.append("end F1.Gen2")
    with open(os.path.join(OUT, "Cases.lean"), "w") as f: f.write("\n".join(lines) + "\n")
    print("mode %s: cases %d leaves %d files %d entries %d" % (mode, len(data), nleaf, len(files), STAT["entries"]),
          STAT, ESTAT, "%.0fs" % (time.time() - t0))

if __name__ == "__main__":
    mode = sys.argv[1] if len(sys.argv) > 1 else "all"
    if mode == "stats": stats()
    else: emit(mode)
