"""guess277.py : a generic guess-and-check engine for family closed forms (track T277).
Johnny Paglino, 2026-11-28.

Input
  * a table source tab(n) -> bool array X[a, d] on a region (rows a in rows(n), d = W*J + r, 0 <= r < W, J in Js(n)),
  * a block width W(n) (n for both F1 and G4), a residue period P (3 for F1), the family parameter M (n = n0 + step*M),
  * an optional reference field REF(n, a, J) -> bool block (the already-proved far field: F for F1, Y for G4).
Form language (the one lp44 verifies; see compile277.py)
  * the (a, J) plane is split by residue class (a mod P, J mod P);
  * in each class a DECISION LIST of rules  cond -> model;  cond is a conjunction of at most KMAX atoms
        beta*a + gamma*J - th1*M  >=  th0      (or <=, or ==),   beta, gamma in [-2, 2], th1 in [-TH1, TH1], th0 integer;
  * a model is REF, or a run list: the block is the union of k runs {lo_i, lo_i + P, ..., hi_i}, each endpoint an affine
    function c0 + c1*M + c2*a + c3*J (exact rationals; integers in every case met).
Fitting: models are hypothesised from one seed block (local gradient in (a, J) from neighbours at the same n, then the
M-coefficient by a Hough vote over the other training n), conditions are grown greedily (most positives, zero negatives),
and the list is built by sequential covering (largest exact rule first).  Fit on TRAIN n, check on HELD-OUT n.
Nothing here reads a hand-made closed form of the region."""
import numpy as np
from fractions import Fraction
from collections import Counter, defaultdict

KMAX = 3; TH1 = 12; BMAX = 2; TSTEP = 3      # M-coefficients in TSTEP*Z: breakpoints affine in n with coefficients in Z/2 (n = 6M+5)

def runs(bits, P):
    """canonical run list of a set of residues: maximal step-P arithmetic runs, sorted by lo; returns tuple (lo,hi,lo,hi,..)."""
    S = set(np.nonzero(bits)[0].tolist()); out = []
    for x in sorted(S):
        if x - P in S: continue
        y = x
        while y + P in S: y += P
        out.append((x, y))
    out.sort()
    return tuple(v for pr in out for v in pr)

class Data:
    """points of one residue class: arrays M, a, J, n, padded descriptor matrix E (k runs -> 2k endpoints), REF flag."""
    def __init__(self):
        self.M = []; self.a = []; self.J = []; self.n = []; self.desc = []; self.ref = []
    def add(self, M, a, J, n, desc, ref):
        self.M.append(M); self.a.append(a); self.J.append(J); self.n.append(n); self.desc.append(desc); self.ref.append(ref)
    def freeze(self):
        for k in ("M", "a", "J", "n"): setattr(self, k, np.array(getattr(self, k), np.int64))
        self.ref = np.array(self.ref, bool); self.k = np.array([len(d) // 2 for d in self.desc], np.int64)
        K = max(1, int(self.k.max())); self.E = np.full((len(self.M), 2 * K), -10**6, np.int64)
        for i, ds in enumerate(self.desc): self.E[i, :len(ds)] = ds
        self.F = np.stack([np.ones(len(self.M), np.int64), self.M, self.a, self.J], 1)
        self.idx = {(int(n), int(a), int(J)): i for i, (n, a, J) in enumerate(zip(self.n, self.a, self.J))}
        self.V = ATOMS[:, 0:1] * self.a[None] + ATOMS[:, 1:2] * self.J[None] - ATOMS[:, 2:3] * self.M[None]
        return self

def build(tab, nlist, rows, Js, W, P, Mof, REF=None):
    """Data per residue class (a mod P, J mod P)."""
    D = defaultdict(Data)
    for n in nlist:
        X = tab(n); M = Mof(n); w = W(n)
        for a in rows(n):
            for J in Js(n):
                blk = X[a, w * J: w * J + w]
                ref = bool(REF is not None and (REF(n, a, J) == blk).all())
                D[(a % P, J % P)].add(M, a, J, n, runs(blk, P), ref)
    for v in D.values(): v.P = P
    return {k: v.freeze() for k, v in D.items()}

# ---------------- atoms ----------------
def atom_space():
    A = []
    for b in range(-BMAX, BMAX + 1):
        for c in range(-BMAX, BMAX + 1):
            if (b, c) == (0, 0) or np.gcd(b, c) != 1: continue
            if b < 0 or (b == 0 and c < 0): continue          # canonical sign; ops >= and <= give both
            for t in range(-TH1, TH1 + 1, TSTEP): A.append((b, c, t))
    return np.array(A, np.int64)
ATOMS = atom_space()

# ---------------- models: "REF" or (k, C) with C an int (2k x 4) matrix over (1, M, a, J) ----------------
def predict(model, d, sel):
    if isinstance(model, str): return d.ref[sel] if model == "REF" else np.zeros(len(sel), bool)
    k, C = model
    ok = d.k[sel] == k
    if k == 0: return ok
    Ev = d.F[sel] @ C.T
    res = ok & (Ev == d.E[sel, :2 * k]).all(1)
    if k >= 2:   # a model's runs may touch (hi + P == lo of another run): then they merge into one canonical run
        lo = Ev[:, 0::2]; hi = Ev[:, 1::2]
        touch = (hi[:, :, None] + d.P == lo[:, None, :]).any((1, 2)) & (d.k[sel] < k)
        for t in np.nonzero(touch)[0]:
            ivs = sorted((int(lo[t, e]), int(hi[t, e])) for e in range(k))
            if any(x > y for x, y in ivs): continue
            S = set(); [S.update(range(x, y + 1, d.P)) for x, y in ivs]
            mx = max(S) + 1; b = np.zeros(mx, bool); b[list(S)] = True
            res[t] = runs(b, d.P) == d.desc[sel[t]]
    return res

DIRS = [(3, 0), (0, 3), (3, 3), (3, -3), (3, 6), (6, 3), (-3, 0), (0, -3), (-3, -3), (-3, 3), (3, -6), (6, -3)]
def hypotheses(d, Rset, seed):
    out = []
    if d.ref[seed]: out.append("REF")
    k = int(d.k[seed]); n0, a0, J0 = int(d.n[seed]), int(d.a[seed]), int(d.J[seed]); v0 = d.E[seed, :2 * k]
    if k == 0: out.append((0, np.zeros((0, 4), np.int64))); return out
    nb = {}
    for u in DIRS:
        j = d.idx.get((n0, a0 + u[0], J0 + u[1]))
        if j is not None and d.k[j] == k: nb[u] = d.E[j, :2 * k] - v0
    grads = [np.zeros((2 * k, 2), np.int64)]
    us = list(nb)
    for x, u in enumerate(us):
        g = np.zeros((2 * k, 2), np.int64)
        e = 0 if u[0] != 0 else 1
        if (nb[u] % u[e] == 0).all(): g[:, e] = nb[u] // u[e]; grads.append(g)
        for w in us[x + 1:]:
            det = u[0] * w[1] - u[1] * w[0]
            if det == 0: continue
            g0 = nb[u] * w[1] - nb[w] * u[1]; g1 = nb[w] * u[0] - nb[u] * w[0]
            if (g0 % det == 0).all() and (g1 % det == 0).all():
                grads.append(np.stack([g0 // det, g1 // det], 1))
    sames = []
    for Ra in (Rset if isinstance(Rset, tuple) else (Rset,)):   # Hough vote on the node's points, then on the whole class
        Ra = np.asarray(Ra, np.int64); sames.append(Ra[(d.k[Ra] == k) & (d.M[Ra] != d.M[seed])])
    seen = set()
    for g in grads:
        if np.abs(g).max() > BMAX: continue
        key = g.tobytes()
        if key in seen: continue
        seen.add(key)
        r0 = v0 - g[:, 0] * a0 - g[:, 1] * J0
        cands = [np.zeros(2 * k, np.int64)]
        for same in sames:
          if len(same):
              ri = d.E[same, :2 * k] - d.a[same, None] * g[:, 0] - d.J[same, None] * g[:, 1]
              dm = (d.M[same] - d.M[seed])[:, None]; diff = ri - r0
              okm = (diff % dm == 0).all(1)
              if okm.any():
                  c1s = diff[okm] // dm[okm]
                  u_, cnt = np.unique(c1s, axis=0, return_counts=True)
                  for t in np.argsort(-cnt)[:3]: cands.append(u_[t])
        for c1 in cands:
            if (c1 % TSTEP != 0).any(): continue
            c0 = r0 - c1 * int(d.M[seed])
            out.append((k, np.stack([c0, c1, g[:, 0], g[:, 1]], 1)))
    return out

# ---------------- conditions: beam search over conjunctions ----------------
def atom_scores(V, pos, top):
    """best thresholds for every atom row of V (natoms x npts) and op; returns up to `top` (score, kp, kn, (ai, op, th))."""
    npos = int(pos.sum()); nneg = len(pos) - npos; res = []
    if V.shape[1] == 0: return res
    for op in (">=", "<=", "=="):
        W = V if op != "<=" else -V
        order = np.argsort(W, axis=1, kind="stable"); vs = np.take_along_axis(W, order, 1); ps = pos[order].astype(np.int64)
        cp = np.cumsum(ps, 1); n_ = vs.shape[1]; idx = np.arange(n_)[None]
        first = np.ones_like(vs, bool); first[:, 1:] = vs[:, 1:] != vs[:, :-1]
        if op != "==":
            before_p = cp - ps                                   # positives strictly before j
            kp = npos - before_p; kn = (n_ - idx) - kp
            valid = first & (kn < nneg)
        else:
            last = np.ones_like(vs, bool); last[:, :-1] = vs[:, 1:] != vs[:, :-1]
            start = np.maximum.accumulate(np.where(first, idx, 0), 1)
            cpb = np.where(start > 0, np.take_along_axis(cp, np.maximum(start - 1, 0), 1), 0)
            kp = cp - cpb; kn = (idx - start + 1) - kp
            valid = last & (kn < nneg) & (kp > 0)
        z = np.where(valid & (kn == 0), kp, -10**9)                # best pure (zero-negative) threshold
        jz = np.argmax(z, 1); bz = z[np.arange(len(jz)), jz]
        for ai in np.argsort(-bz)[:2]:
            if bz[ai] <= 0: break
            th = vs[ai, jz[ai]] if op != "<=" else -vs[ai, jz[ai]]
            res.append((10**8 + int(bz[ai]), int(bz[ai]), 0, (int(ai), op, int(th))))
        sc = np.where(valid, kp - 4 * kn, -10**9)
        j = np.argmax(sc, 1); best = sc[np.arange(len(j)), j]
        for ai in np.argsort(-best)[:top]:
            if best[ai] <= -10**9: break
            th = vs[ai, j[ai]] if op != "<=" else -vs[ai, j[ai]]
            res.append((int(best[ai]), int(kp[ai, j[ai]]), int(kn[ai, j[ai]]), (int(ai), op, int(th))))
    pure = sorted([x for x in res if x[2] == 0], key=lambda x: -x[1])[:3]
    imp = sorted([x for x in res if x[2] > 0], key=lambda x: -x[0])[:top]
    return pure + imp
def holds_idx(d, sel, cond):
    ok = np.ones(len(sel), bool)
    for ai, op, th in cond:
        v = d.V[ai, sel]
        ok &= (v >= th) if op == ">=" else (v <= th) if op == "<=" else (v == th) if op == "==" else (v != th)
    return ok
BEAM = 6; EXT = 6; MINSUP = 3   # overridden by drivers (set_minsup)
def grow(d, R, pos, nM):
    """best conjunction of <= KMAX atoms with zero negatives on R, supported at >= min(MINSUP, nM) training M."""
    need = min(MINSUP, nM)
    def ok_support(m):
        return len(np.unique(d.M[R[m & pos]])) >= need
    beam = [((), np.ones(len(R), bool))]; best = None
    if not (~pos).any() and ok_support(np.ones(len(R), bool)): return [], int(pos.sum())
    for depth in range(KMAX):
        new = []
        for cond, m in beam:
            sub = np.nonzero(m)[0]
            for sc, kp, kn, at in atom_scores(d.V[:, R[sub]], pos[sub], EXT):
                m2 = m.copy(); m2[sub] = holds_idx(d, R[sub], [at])
                c2 = cond + (at,)
                if kn == 0:
                    if ok_support(m2) and (best is None or kp > best[1]): best = (list(c2), kp)
                else: new.append((kp - 4 * kn, c2, m2))
        new.sort(key=lambda x: -x[0]); beam = [(c, m) for _, c, m in new[:BEAM]]
        if not beam: break
    return best

def fit_class(d, train_M, val_M=(), seeds_per_round=60, nhyp=20, rng=None, verbose=False):
    """sequential covering.  Rules are fitted on train_M; a candidate rule is accepted only if it is also exact on the
    still-uncovered points of val_M (the validation n), else the next candidate is tried."""
    rng = rng or np.random.default_rng(0)
    R = np.array([i for i in range(len(d.M)) if d.M[i] in train_M], np.int64)
    Rv = np.array([i for i in range(len(d.M)) if d.M[i] in val_M], np.int64)
    DL = []; nM = len(train_M); rejected = 0
    while len(R):
        seeds = R if len(R) <= seeds_per_round else rng.choice(R, seeds_per_round, replace=False)
        hyps = {}; Rset = R.tolist()
        for s in seeds:
            for mdl in hypotheses(d, Rset, int(s)):
                key = "REF" if isinstance(mdl, str) else (mdl[0], mdl[1].tobytes())
                if key not in hyps:
                    pos = predict(mdl, d, R)
                    if len(np.unique(d.M[R[pos]])) >= min(MINSUP, nM): hyps[key] = (int(pos.sum()), mdl, pos)
        cands = []
        for cnt, mdl, pos in sorted(hyps.values(), key=lambda x: -x[0])[:nhyp]:
            g = grow(d, R, pos, nM)
            if g is not None: cands.append((g[1], -len(g[0]), g[0], mdl))
        cands.sort(key=lambda x: (-x[0], -x[1]))
        pick = None
        for cnt, _, cond, mdl in cands:
            if len(Rv):
                m = holds_idx(d, Rv, cond)
                if m.any() and not predict(mdl, d, Rv[m]).all(): rejected += 1; continue
            pick = (cnt, cond, mdl); break
        if pick is None: return DL, R
        cnt, cond, mdl = pick; DL.append((cond, mdl))
        R = R[~holds_idx(d, R, cond)]
        if len(Rv): Rv = Rv[~holds_idx(d, Rv, cond)]
        if verbose: print("   rule %2d covers %4d  left %4d  %s -> %s" % (len(DL), cnt, len(R), showcond(cond), show(mdl)), flush=True)
    if verbose and rejected: print("   candidates rejected by validation:", rejected)
    if verbose and len(Rv): print("   validation points left uncovered:", len(Rv))
    return DL, R

def apply(DL, d, sel):
    sel = np.array(sel, np.int64); which = np.full(len(sel), -1); ok = np.zeros(len(sel), bool)
    for j, (cond, mdl) in enumerate(DL):
        m = (which == -1) & holds_idx(d, sel, cond)
        if m.any(): which[m] = j; ok[m] = predict(mdl, d, sel[m])
    return which, ok

def show(mdl):
    if isinstance(mdl, str): return mdl
    k, C = mdl
    def f(row):
        s = ""
        for c, nm in zip(row, ("", "M", "a", "J")):
            if c == 0: continue
            s += ("%+d" % c) + (nm and "*" + nm)
        return s.lstrip("+") or "0"
    return "runs%d[" % k + ", ".join("%s..%s" % (f(C[2 * i]), f(C[2 * i + 1])) for i in range(k)) + "]"
def showcond(cond):
    out = []
    for ai, op, th in cond:
        b, c, t = ATOMS[ai]; s = ""
        if b: s += "%+da" % b
        if c: s += "%+dJ" % c
        if t: s += "%+dM" % -t
        out.append("%s %s %d" % (s.lstrip("+"), op, th))
    return " & ".join(out) if out else "true"

# ======================= model tree (recursive partitioning) =======================
# A node holds training points S.  Leaf: one model reproduces every block of S.  Otherwise split on the atom/threshold that
# maximises (best model's inliers on the left) + (best model's inliers on the right), over a pool of hypotheses from S.
# The tree is returned as a decision list (one rule per leaf, the path conditions; '!=' and strict sides are negations).
TREE_DEPTH = 16; NHYP_NODE = 40; SEEDS_NODE = 40
import os as _os
EQ_SPLITS = _os.environ.get("EQ", "0") == "1"   # '==' splits cut single lines, which do not extrapolate in n; off by default
def node_hyps(d, S, rng):
    seeds = S if len(S) <= SEEDS_NODE else rng.choice(S, SEEDS_NODE, replace=False)
    hy = {}; Sl = (S, S0) if S0 is not None else S
    if d.ref[S].any(): hy["REF"] = ("REF", d.ref[S])
    for s in seeds:
        for mdl in hypotheses(d, Sl, int(s)):
            key = "REF" if isinstance(mdl, str) else (mdl[0], mdl[1].tobytes())
            if key not in hy:
                pm = predict(mdl, d, S)
                if len(np.unique(d.M[S[pm]])) >= min(MINSUP, len(np.unique(d.M[S]))): hy[key] = (mdl, pm)
    L = sorted(hy.values(), key=lambda x: -x[1].sum())[:NHYP_NODE]
    return [m for m, _ in L], np.array([p for _, p in L])
def simplicity(mdl):
    if isinstance(mdl, str): return -1
    return int((mdl[1] != 0).sum())
def cover_labels(Hm):
    """greedy set cover: label each point by the first (largest remaining) hypothesis that fits it; -1 if none."""
    lab = np.full(Hm.shape[1], -1); left = np.ones(Hm.shape[1], bool); k = 0
    while left.any():
        c = (Hm & left).sum(1); j = int(np.argmax(c))
        if c[j] == 0: break
        m = Hm[j] & left; lab[m] = k; left &= ~m; k += 1
    lab[lab == -1] = k
    return lab, k + 1
def best_split(d, S, Hm):
    """Gini split on the cover labels; returns (score, tie, (ai, op, th))."""
    lab, K = cover_labels(Hm); Y = np.zeros((K, len(S)), np.int32); Y[lab, np.arange(len(S))] = 1
    tot = Y.sum(1); n = len(S); best = None
    V = d.V[:, S]
    def gini(cnt, sz):  # weighted impurity sum over children: sz - sum cnt^2 / sz
        return sz - (cnt.astype(np.float64) ** 2).sum(0) / np.maximum(sz, 1)
    for ai in range(V.shape[0]):
        v = V[ai]; order = np.argsort(v, kind="stable"); vs = v[order]
        b = np.nonzero(vs[1:] != vs[:-1])[0] + 1
        if len(b) == 0: continue
        Yc = np.cumsum(Y[:, order], 1)
        left = Yc[:, b - 1]; right = tot[:, None] - left
        imp = gini(left, b) + gini(right, n - b)
        j = int(np.argmin(imp))
        cand = (-float(imp[j]), -abs(int(ATOMS[ai, 2])), (ai, ">=", int(vs[b[j]])))
        if best is None or cand[:2] > best[:2]: best = cand
        starts = np.r_[0, b]; ends = np.r_[b, len(vs)]; sz = ends - starts
        grp = np.add.reduceat(Y[:, order], starts, axis=1)
        imp2 = gini(grp, sz) + gini(tot[:, None] - grp, n - sz)
        j2 = int(np.argmin(imp2))
        cand = (-float(imp2[j2]), -abs(int(ATOMS[ai, 2])), (ai, "==", int(vs[starts[j2]])))
        if EQ_SPLITS and cand[:2] > best[:2]: best = cand
    return best
def neg_atom(at):
    ai, op, th = at
    return (ai, "<=", th - 1) if op == ">=" else (ai, "!=", th)
def build_tree(d, S, path, rng, out, depth=0, log=None):
    mods, Hm = node_hyps(d, S, rng)
    full = [m for m, h in zip(mods, Hm) if h.all()]
    if full:
        mdl = min(full, key=leafkey(d)); out.append((list(path), mdl)); return
    if depth >= TREE_DEPTH or len(mods) == 0:
        out.append((list(path), "UNFIT")); log and log("   UNFIT leaf, %d points, path %s" % (len(S), showcond(path))); return
    sc, _, at = best_split(d, S, Hm)
    m = holds_idx(d, S, [at])
    if m.all() or not m.any():
        out.append((list(path), "UNFIT")); return
    build_tree(d, S[m], path + [at], rng, out, depth + 1, log)
    build_tree(d, S[~m], path + [neg_atom(at)], rng, out, depth + 1, log)
S0 = None
def leafkey(d):
    """leaf choice among models fitting the whole node: most training n where the model holds somewhere in the class,
    then most training points, then fewest nonzero coefficients (a node seen at one n cannot fix the M-slope itself)."""
    def key(mdl):
        pm = predict(mdl, d, S0)
        return (-len(np.unique(d.M[S0[pm]])), -int(pm.sum()), simplicity(mdl))
    return key
def fit_tree(d, train_M, seed=0, verbose=False):
    global S0
    rng = np.random.default_rng(seed)
    S = np.array([i for i in range(len(d.M)) if d.M[i] in train_M], np.int64); out = []; S0 = S
    build_tree(d, S, [], rng, out, log=print if verbose else None)
    return out
