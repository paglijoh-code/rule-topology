#!/usr/bin/env python3
"""corner.py : T28 library + per-pair analysis. Tail automaton N(S1,n) and the true table's path in it.
Run: nice .venv/bin/python -I m11/t28_corner/corner.py walls|negs i0 i1 [A D]   (appends to out_<grp>.jsonl)
Tail = (period, bytes) with x[d mod period], d absolute. State = tuple of the m previous tails (oldest first)."""
import sys, os, json, time, importlib.util
import numpy as np
from math import gcd
H = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("ff", os.path.join(H, "..", "t26_farfield", "ff.py"))
ff = importlib.util.module_from_spec(spec); spec.loader.exec_module(ff)
ZERO = (1, b"\x00")
def lcm(*xs):
    r = 1
    for x in xs: r = r * x // gcd(r, x)
    return r
def norm(x):
    """minimal period of the periodic 0/1 array x (indexed by d mod len)"""
    x = np.asarray(x, dtype=np.uint8); L = len(x)
    for t in range(1, L + 1):
        if L % t == 0 and np.array_equal(np.tile(x[:t], L // t), x): return (t, x[:t].tobytes())
def arr(t, L):
    x = np.frombuffer(t[1], dtype=np.uint8); return np.tile(x, L // t[0]).astype(bool)

def tails(R, S, n, kmax=24, lomin=None):
    """exact tails of rows 0..: (list of tails, list of onset e0, list of multiplier k). Stops at the first row
    without a certificate inside the window. lomin[a] = least d from which row a obeys the rule (held cells).
    Certificate: CONVERSE Thm 1.1 (m cells repeating at lag pi, d >= lo)."""
    m = max(S); D = R.shape[1]; e0 = []; T = []; K = []
    for a in range(len(R)):
        ups = [(a - s, s) for s in S if a >= s]
        lo = max([m, (lomin or {}).get(a, 0)] + [e0[b] - s for b, s in ups]); L = lcm(n, *[T[b][0] for b, s in ups]); r = R[a]; ok = False
        for k in range(1, kmax + 1):
            pi = L * k
            if lo + pi + m > D: break
            eq = (r[lo:D - pi] == r[lo + pi:D]).astype(np.int32)
            if len(eq) < m: break
            z = np.nonzero(np.convolve(eq, np.ones(m, np.int32), "valid") == m)[0]
            if len(z) and lo + int(z[0]) + pi <= D:
                z = lo + int(z[0]); x = np.zeros(pi, np.uint8); d = np.arange(z, z + pi); x[d % pi] = r[z:z + pi]
                t = norm(x); T.append(t); e0.append(z); K.append(k); ok = True; break
        if not ok: break
    return T, e0, K

_cache = {}
def succ(S, n, state, percap=None):
    """all candidate tails of the next row: one per periodic point of the driven in-row map Pi.
    Returns list of tails, or None if a period exceeds percap."""
    key = (tuple(S), n, state)
    if key in _cache: return _cache[key]
    m = max(S); ups = [state[m - s] for s in S]; L = lcm(n, *[u[0] for u in ups])
    if percap and L > percap: return None
    d = np.arange(L); g = (d % n != 0)
    for s, u in zip(S, ups): g &= ~arr(u, L)[(d + s) % L]
    mask = sum(1 << (s - 1) for s in S); full = (1 << m) - 1
    gl = g.tolist()
    def step(st, dd):
        return ((st << 1) | ((st & mask) == 0)) & full if gl[dd] else (st << 1) & full
    img = np.arange(1 << m, dtype=np.int64)           # set of windows at d = 0 (mod L); nested decreasing
    while True:
        cur = img
        for dd in range(L): cur = np.unique(step(cur, dd))
        if len(cur) == len(img): break
        img = cur
    Pi = {}
    for w in img.tolist():
        c = w
        for dd in range(L):
            b = 1 if (gl[dd] and (c & mask) == 0) else 0
            c = ((c << 1) | b) & full
        Pi[w] = c
    out = []
    for w in Pi:
        ell = 1; y = Pi[w]
        while y != w: y = Pi[y]; ell += 1
        if percap and ell * L > percap: _cache[key] = None; return None
        x = np.zeros(ell * L, np.uint8); c = w
        for dd in range(ell * L):
            b = 1 if (gl[dd % L] and (c & mask) == 0) else 0
            x[dd] = b; c = ((c << 1) | b) & full
        out.append(norm(x))
    out = sorted(set(out)); _cache[key] = out; return out

def closure(S, n, start, cap=2000, percap=None, tcap=8.0):
    """reachable set of the tail automaton from `start` (breadth first).
    Returns (finite?, dict state->list of succ states, reason)."""
    t0 = time.process_time(); G = {}; layer = [start]
    while layer:
        nxt = []
        for s in layer:
            if s in G: continue
            if len(G) >= cap: return False, G, "cap"
            if time.process_time() - t0 > tcap: return False, G, "time"
            c = succ(S, n, s, percap)
            if c is None: return False, G, "period"
            G[s] = [s[1:] + (t,) for t in c]; nxt.extend(G[s])
        layer = [x for x in set(nxt) if x not in G]
    return True, G, ""

def sccs(G):
    """nontrivial strongly connected components (iterative Tarjan). Returns list of lists of states."""
    idx = {}; low = {}; on = set(); stack = []; out = []; cnt = 0
    for r in G:
        if r in idx: continue
        work = [(r, 0)]
        while work:
            v, i = work.pop()
            if i == 0: idx[v] = low[v] = cnt; cnt += 1; stack.append(v); on.add(v)
            rec = False
            for j in range(i, len(G[v])):
                w = G[v][j]
                if w not in idx: work.append((v, j + 1)); work.append((w, 0)); rec = True; break
                if w in on: low[v] = min(low[v], idx[w])
            if rec: continue
            if low[v] == idx[v]:
                comp = []
                while True:
                    w = stack.pop(); on.discard(w); comp.append(w)
                    if w == v: break
                if len(comp) > 1 or v in G[v]: out.append(comp)
            if work: u = work[-1][0]; low[u] = min(low[u], low[v])
    return out

def summary(G):
    """(p*, number of nontrivial SCCs, number that are simple cycles, number of those with no exit (traps),
    sorted lengths of the simple-cycle SCCs)"""
    ps = lcm(*[t[0] for s in G for t in s]); C = sccs(G); simple = 0; traps = 0; lens = []
    for comp in C:
        cs = set(comp)
        if all(sum(1 for w in set(G[v]) if w in cs) == 1 for v in comp):
            simple += 1; lens.append(len(comp))
            if all(len(set(G[v])) == 1 for v in comp): traps += 1
    return ps, len(C), simple, traps, sorted(lens)

def cyc_states(G):
    return set(v for comp in sccs(G) for v in comp)

def analyse(S, n, A=800, D=2400, do0=True, capn=40000, tc=6.0):
    S = sorted(S); m = S[-1]; R = ff.table(S, n, A, D); T, e0, K = tails(R, S, n); Ac = len(T)
    out = {"S1": S, "n": n, "m": m, "A": A, "D": D, "Acert": Ac}
    Tm = [ZERO] * m + T; st = lambda a: tuple(Tm[a:a + m])        # state before row a
    # P1 + branching along the true path
    bad = 0; c = []
    for a in range(Ac):
        sc = succ(S, n, st(a)); c.append(len(sc)); bad += T[a] not in sc
    out["P1_fail"] = bad
    # periods
    pers = [t[0] for t in T]; run = 1; ap = 0
    for a, x in enumerate(pers):
        y = lcm(run, x)
        if y != run: run = y; ap = a
    out["pi0"] = pers[0] if pers else None; out["p_lcm"] = run; out["a_p"] = ap
    out["mult_rows"] = [a for a in range(Ac) if K[a] > 1][:40]; out["mult_last"] = max([a for a in range(Ac) if K[a] > 1], default=None)
    # q, a_F
    q = aF = None
    for qq in range(1, Ac // 4 + 1):
        a0 = Ac - qq
        while a0 > 0 and T[a0 - 1] == T[a0 - 1 + qq]: a0 -= 1
        if a0 <= Ac - 4 * qq and a0 + m + qq <= Ac: q, aF = qq, a0; break
    out["q"] = q; out["aF"] = aF
    if q:
        out["p"] = lcm(*[T[a][0] for a in range(aF, aF + q)])
        out["pre_at_aF"] = max(e0[:aF + q]); out["maxpre"] = max(e0)
        out["branch_rows_pre"] = sum(1 for a in range(aF + m) if c[a] > 1)
        out["bits_pre"] = round(float(sum(np.log2(c[a]) for a in range(aF + m))), 1)
        cyc = [c[a] for a in range(aF + m, aF + m + q)]
        out["nonY_classes"] = sum(1 for x in cyc if x > 1); out["cyc_branch"] = sorted(set(cyc))
        out["maxc"] = max(c)
        # witnesses of non-functionality at history depth m, 2m, 4m
        for k in (1, 2, 4):
            seen = {}; last = None; cnt = 0
            for a in range(Ac):
                key = tuple(Tm[max(0, a + m - k * m):a + m]) if a + m - k * m >= 0 else None
                if key is None: continue
                if key in seen and T[a] not in seen[key]: cnt += 1; last = a
                seen.setdefault(key, set()).add(T[a])
            out["wit%d" % k] = cnt; out["wit%d_last" % k] = last
        # closure from the periodic regime
        fin, G, why = closure(S, n, st(aF + m), cap=capn, percap=64 * out["p"], tcap=tc)
        out["G_fin"] = fin; out["G_n"] = len(G); out["G_why"] = why
        if fin:
            ps, nc, ns, nt, lens = summary(G); out["G_pstar"] = ps; out["G_scc"] = [nc, ns, nt]; out["G_is_cycle"] = (len(G) == q)
    if do0:
        fin, G, why = closure(S, n, tuple([ZERO] * m), cap=capn, percap=64 * (out.get("p") or 8 * n), tcap=tc)
        out["G0_fin"] = fin; out["G0_n"] = len(G); out["G0_why"] = why
        if fin:
            ps, nc, ns, nt, lens = summary(G); out["G0_pstar"] = ps; out["G0_scc"] = [nc, ns, nt]; out["G0_cyclens"] = lens[:30]
            path = [st(a) for a in range(Ac)]; out["G0_path_in"] = all(x in G for x in path)
            if q:
                comp = next((c for c in sccs(G) if st(aF + m) in set(c)), None)
                out["F_scc_size"] = len(comp) if comp else None
                out["F_trap"] = bool(comp) and all(len(set(G[v])) == 1 for v in comp)
    return out

if __name__ == "__main__":
    grp = sys.argv[1]; i0, i1 = int(sys.argv[2]), int(sys.argv[3])
    A = int(sys.argv[4]) if len(sys.argv) > 4 else 800; D = int(sys.argv[5]) if len(sys.argv) > 5 else 2400
    L = ff.walls() if grp == "walls" else ff.negs()
    t0 = time.process_time()
    with open(os.path.join(H, "out_%s.jsonl" % grp), "a") as f:
        for i in range(i0, min(i1, len(L))):
            S, n = L[i]; t1 = time.process_time(); o = analyse(S, n, A, D, do0=False, tc=3.0); o["i"] = i; o["cpu"] = round(time.process_time() - t1, 1)
            f.write(json.dumps(o) + "\n"); f.flush()
            print(i, S, n, {k: o[k] for k in o if k not in ("S1", "n", "mult_rows")}, flush=True)
            if time.process_time() - t0 > 85: print("STOP at", i + 1); break
