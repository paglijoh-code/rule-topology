#!/usr/bin/env python3
"""ff.py : library for T26. Table with an arbitrary start, far-field extraction, comparison up to translation,
synchronisation (Y) per row class, and the cylinder row map (an S1,n-only candidate for F).
Conventions: W(a,b), a,b >= 0; R[a][d] = W(a,a+d), d >= 0. Forced-N cells: b - a = delta (mod n)."""
import json, os, numpy as np
from math import gcd
H = os.path.dirname(os.path.abspath(__file__))

def table(S, n, A, D, delta=0, seedA=None, seedB=None, fix=None):
    """seedA[k][b] = value of cell (a = k-m, b), b < seedA.shape[1]; seedB[k][a] = value of cell (a, b = k-m).
    Cells outside the quadrant not covered by a seed are 0. Returns R (A+1, D)."""
    S = sorted(S); m = S[-1]; T = 2 * A + D
    Y = np.zeros((m + 1, m + A + 1), dtype=bool)          # Y[t % (m+1)][m + a] = W(a, t - a), a in [-m, A]
    R = np.zeros((A + 1, D), dtype=bool); a = np.arange(A + 1)
    forced = [((r - 2 * a - delta) % n == 0) for r in range(n)]
    byt = {}
    for (fa, fb), v in (fix or {}).items(): byt.setdefault(fa + fb, []).append((fa, v))   # cells held at value v
    wA = seedA.shape[1] if seedA is not None else 0; wB = seedB.shape[1] if seedB is not None else 0
    for t in range(-m, T):
        cur = Y[t % (m + 1)]; cur[:] = False
        if t >= 0:
            bad = forced[t % n].copy()
            if t < A: bad[t + 1:] = True
            for s in S:
                row = Y[(t - s) % (m + 1)]
                bad |= row[m - s:m - s + A + 1]; bad |= row[m:m + A + 1]
            np.logical_not(bad, out=cur[m:])
            for fa, v in byt.get(t, ()): cur[m + fa] = v
            lo = max(0, (t - D + 2) // 2); hi = min(A, t // 2)
            if lo <= hi:
                xs = a[lo:hi + 1]; R[xs, t - 2 * xs] = cur[m + lo:m + hi + 1]
        if wA:
            for k in range(m):                            # a = k - m, b = t - a
                b = t - (k - m)
                if 0 <= b < wA: cur[k] = seedA[k, b]
        if wB:
            for k in range(m):                            # b = k - m, a = t - b
                aa = t - (k - m)
                if 0 <= aa < min(wB, A + 1): cur[m + aa] = seedB[k, aa]
    return R

def far(R, n, r0, c0, pmax=None, qmax=None):
    """Far field on the window rows >= r0, cols >= c0: least p (multiple of n) and q with the window exactly
    (q,p)-periodic. Returns (q, p, B) with B[i][j] = F(r0+i, j) (column index mod p, absolute d), or None."""
    Wn = R[r0:, c0:]; Wa, Wd = Wn.shape
    pmax = pmax or Wd // 3; qmax = qmax or Wa // 3
    p = next((p for p in range(n, pmax + 1, n) if np.array_equal(Wn[:, p:], Wn[:, :-p])), None)
    if p is None: return None
    q = next((q for q in range(1, qmax + 1) if np.array_equal(Wn[q:], Wn[:-q])), None)
    if q is None: return None
    c = c0 + (-c0) % p
    return q, p, R[r0:r0 + q, c:c + p].copy()

def same(F1, F2, n, res=0):
    """Is F2(a,d) = F1(a+i, d+j) for some i and some j = res (mod n)? Returns (i,j) or None."""
    if F1 is None or F2 is None or F1[0] != F2[0] or F1[1] != F2[1]: return None
    q, p, B1 = F1; B2 = F2[2]
    if B1.sum() != B2.sum(): return None
    for j in range(res % n, p, n):
        C = np.roll(B1, -j, axis=1)
        for i in range(q):
            if np.array_equal(np.roll(C, -i, axis=0), B2): return (i, j)
    return None

def pimap(S, n, p, uppers, legal=None):
    """Cylinder in-row map Pi on windows (ints, bit k = x(d-1-k)), one turn d = 0..p-1.
    uppers[s] = tail of row a-s as a length-p array. Returns the array Pi[window] for all 2^m windows."""
    m = max(S); st = np.arange(1 << m, dtype=np.int64); mask = sum(1 << (s - 1) for s in S)
    for d in range(p):
        ok = (d % n != 0) if legal is None else legal[d]
        if ok and not any(uppers[s][(d + s) % p] for s in S): bit = ((st & mask) == 0).astype(np.int64)
        else: bit = 0
        st = ((st << 1) | bit) & ((1 << m) - 1)
    return st

def ysync(S, n, F):
    """per row class i of F: number of periodic points of Pi (1 = synchronised (Y)) and number of Pi-cycles."""
    q, p, B = F; m = max(S); out = []
    for i in range(q):
        up = {s: B[(i - s) % q] for s in S}; Pi = pimap(S, n, p, up)
        img = np.arange(1 << m)
        for _ in range(64):
            new = np.unique(Pi[img])
            if len(new) == len(img): break
            img = new
        seen = set(); cyc = 0
        for x in img:
            x = int(x)
            if x in seen: continue
            cyc += 1
            while x not in seen: seen.add(x); x = int(Pi[x])
        out.append((len(img), cyc))
    return out

def cyl(S, n, p, rows=4000, start="zero", rng=None, d0=0):
    """Cylinder row map from the empty strip (rows a < 0 are 0, as in the true table), working period p fixed.
    Row a: run the in-row recurrence on Z/p with uppers = the previous tails, from the window given by `start`
    ("zero": empty window at d = d0; "rand": random window) until the window at d = d0 recurs; the tail is the
    cycle if its length is one turn, else fail (period would multiply). Stops when the m-tuple of tails recurs.
    Returns (q, p, B, a_first) or a string reason."""
    S = sorted(S); m = S[-1]; tails = [np.zeros(p, bool) for _ in range(m)]; seen = {}; hist = []
    for a in range(rows):
        up = {s: tails[-s] for s in S}; x = np.zeros(p, bool)
        w = [0] * m if start == "zero" else [int(v) for v in rng.integers(0, 2, m)]
        # w[k] = x(d-1-k)
        wins = {}; turn = 0
        while True:
            key = tuple(w)
            if key in wins: break
            wins[key] = turn
            for d in range(d0, d0 + p):
                dd = d % p
                v = (dd % n != 0) and not any(up[s][(dd + s) % p] for s in S) and not any(w[s - 1] for s in S)
                x[dd] = v; w = [int(v)] + w[:-1]
            turn += 1
        if turn - wins[key] != 1: return "period multiplies at row %d (x%d)" % (a, turn - wins[key])
        tails.append(x); tails.pop(0); hist.append(x)
        k = b"".join(np.packbits(t).tobytes() for t in tails)
        if k in seen:
            a0 = seen[k]; q = a - a0
            return q, p, np.array(hist[a0 + 1:a + 1]), a0
        seen[k] = a
    return "no recurrence in %d rows" % rows

def walls():
    ex = {((4, 9, 14), 11), ((2, 4, 6, 8, 13, 14), 9)}; L = []
    for l in open(os.path.join(H, "..", "t10_misfits", "misfit_table.jsonl")):
        r = json.loads(l)
        if r["grp"] == "wall" and (tuple(r["S1"]), r["n"]) not in ex: L.append((tuple(r["S1"]), r["n"]))
    return L

def negs(k=50, seed=26):
    L = []
    for l in open(os.path.join(H, "..", "t10_misfits", "misfit_table.jsonl")):
        r = json.loads(l)
        if r["grp"] == "neg" and r["q"] and r["p"] and r["q"] <= 120 and r["p"] <= 160: L.append((tuple(r["S1"]), r["n"]))
    rng = np.random.default_rng(seed); idx = sorted(rng.choice(len(L), size=min(k, len(L)), replace=False))
    return [L[i] for i in idx]

def seeds(m, w, rng, sym):
    sa = rng.random((m, w)) < 0.5
    sb = sa.copy() if sym else (rng.random((m, w)) < 0.5)
    return sa, sb

def canon(F, n, delta=0):
    """Hashable key of the translation class of F (translations (i, j), n | j), after moving the forced
    residue of a shifted game to d = 0 (mod n)."""
    if F is None: return None
    q, p, B = F; B = np.roll(B, -delta, axis=1); best = None
    for j in range(0, p, n):
        C = np.roll(B, -j, axis=1)
        for i in range(q):
            k = np.packbits(np.roll(C, -i, axis=0)).tobytes()
            if best is None or k < best: best = k
    return (q, p, best)
