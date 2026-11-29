#!/usr/bin/env python3
"""uv114.py : T114 test of (UV) "unique viable continuation" on one wall (FD.md s3, s4). Read-only use of
m11/t96_fa/fa96.py (its imports of prod.py, its row window from out_bridge92.jsonl, and its conventions for strips,
long runs and states), nothing written.
  nice .venv/bin/python -I m11/t114_fd/uv114.py i [recfile]  >> m11/t114_fd/out_uv114.jsonl

Continuation graph G on Q-periodic strips pi (m x Q blocks, absolute column phase): pi -> (rows 2..m of pi, rho) for
every Q-periodic solution rho on Z of  rho(d) = g_pi(d) prod_s (1 - rho(d-s)),  g_pi(d) = [n !| d] prod_s (1 - pi_(s)(d+s)).
The Q-periodic solutions are the fixed points of the window map over one period (AS.md Lemma C').
A state is viable if an infinite path of G starts at it (equivalently: it reaches a cycle of G).
(UV) at pi: exactly one out-neighbour of pi is viable.
Output: the (FD) conflict count recomputed here; for every tail or run state seen in the window that has more than
one continuation: which continuation the table takes, how many of the 2^m windows at column phase 0 flow to each
(basin), and for each continuation not taken: the numbers of distinct states at distance 1, 2, ... in G (level
sizes, cut at 1500) and an infinite path found by depth-first search (a cycle of G, or a return to an observed
tail state). uv_fails_tail = number of not-taken continuations of tail states that are viable."""
import sys, os, json, time
import numpy as np
H = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(H, "..", "t96_fa"))
import fa96
prod = fa96.prod; C = prod.C


def solutions(pi, S, n, m, Q, jmax=4):
    """all Q-periodic solutions of the in-row recursion forced by pi (list of length-Q uint8 arrays, residues 0..Q-1)."""
    g = np.ones(Q, dtype=np.int64)
    for d in range(Q):
        if d % n == 0: g[d] = 0; continue
        for s in S:
            if pi[m - s, (d + s) % Q]: g[d] = 0; break
    mask = sum(1 << (s - 1) for s in S); full = (1 << m) - 1
    cur = np.arange(1 << m, dtype=np.int64)
    for t in range(jmax * Q):                       # fixed points of Phi lie in the image of every power of Phi
        bit = g[t % Q] * ((cur & mask) == 0)
        cur = np.unique(((cur << 1) | bit) & full)
    c2 = cur.copy()
    for u in range(Q):
        bit = g[u] * ((c2 & mask) == 0); c2 = ((c2 << 1) | bit) & full
    sols = []
    for st in [int(x) for x in cur[c2 == cur]]:
        o = np.zeros(Q, dtype=np.uint8)
        for u in range(Q):
            bit = int(g[u]) * int((st & mask) == 0); o[u] = bit; st = ((st << 1) | bit) & full
        sols.append(o)
    return sols, int(len(cur))


class Graph:
    def __init__(self, S, n, m, Q):
        self.S, self.n, self.m, self.Q = S, n, m, Q
        self.out = {}; self.nonper = {}
    def succ(self, kb):
        v = self.out.get(kb)
        if v is None:
            pi = np.frombuffer(kb, dtype=np.uint8).reshape(self.m, self.Q)
            sols, left = solutions(pi, self.S, self.n, self.m, self.Q)
            v = self.out[kb] = [np.vstack([pi[1:], r[None, :]]).tobytes() for r in sols]
            self.nonper[kb] = left - len(sols)       # eventual-image windows that are not fixed (longer cycles)
        return v
    def torus_check(self, cyc):
        """independent check of a cycle of G: its last rows, as a doubly periodic field, must satisfy rule (1) everywhere."""
        F = np.array([np.frombuffer(k, dtype=np.uint8).reshape(self.m, self.Q)[-1] for k in cyc], dtype=np.uint8)
        return torus_violations(F, self.S, self.n)
    def levels(self, kb, depth=40, cap=1500):
        """numbers of distinct states at distance 1, 2, ... from kb (stops at depth, at 0, or above cap)."""
        lev = {kb}; sizes = []
        for _ in range(depth):
            nxt = set()
            for k in lev: nxt.update(self.succ(k))
            sizes.append(len(nxt)); lev = nxt
            if not lev or len(lev) > cap: break
        return sizes
    def find_cycle(self, kb, known, budget=6000):
        """depth-first search from kb for an infinite path: a cycle of G, or a state of `known` (states already
        known to be viable). Returns dict(kind, steps_to, cycle_length) or None if the budget ran out / all dead."""
        path = [kb]; pos = {kb: 0}; it = [iter(self.succ(kb))]; dead = set(); n = 0
        while path and n < budget:
            try: k2 = next(it[-1])
            except StopIteration:
                d = path.pop(); del pos[d]; dead.add(d); it.pop(); continue
            n += 1
            if k2 in known: return dict(kind="rejoins_known", steps_to=len(path))
            if k2 in pos:
                return dict(kind="cycle", steps_to=pos[k2], cycle_length=len(path) - pos[k2],
                            rule_violations_on_torus=self.torus_check(path[pos[k2]:]))
            if k2 in dead: continue
            pos[k2] = len(path); path.append(k2); it.append(iter(self.succ(k2)))
        return None if path else dict(kind="dead")


def torus_violations(F, S, n):
    """F: c x Q 0/1 array read as a field with periods (c, 0) and (0, Q) in (a, d). Number of cells violating rule (1)."""
    c, Q = F.shape; want = np.ones_like(F)
    want[:, np.arange(Q) % n == 0] = 0
    for s in S:
        want &= 1 - np.roll(np.roll(F, s, axis=0), -s, axis=1)      # R_{a-s}(d+s)
        want &= 1 - np.roll(F, s, axis=1)                           # R_a(d-s)
    return int(np.count_nonzero(want != F))


def basins(pi, S, n, m, Q, jmax=8):
    """how many of the 2^m windows at column phase 0 flow to each Q-periodic solution (and how many to none)."""
    g = np.ones(Q, dtype=np.int64)
    for d in range(Q):
        if d % n == 0: g[d] = 0; continue
        for s in S:
            if pi[m - s, (d + s) % Q]: g[d] = 0; break
    mask = sum(1 << (s - 1) for s in S); full = (1 << m) - 1
    cur = np.arange(1 << m, dtype=np.int64)
    for t in range(jmax * Q):
        bit = g[t % Q] * ((cur & mask) == 0); cur = ((cur << 1) | bit) & full
    vals, cnts = np.unique(cur, return_counts=True)
    return {int(v): int(c) for v, c in zip(vals, cnts)}


def run(i, recfile=None):
    t0 = time.process_time()
    rec = None
    for ln in open(recfile or os.path.join(H, "..", "t92_bridge", "out_bridge92.jsonl")):
        o = json.loads(ln)
        if recfile or (o.get("i") == i and o["D"] == 7000): rec = o
    A = rec["A"]; D = rec["D"]
    S, n = C.ff.walls()[i]; S = sorted(S); m = S[-1]
    Q = rec["Q"]; q = rec["q"]; a_lo = rec["src"][0]; a_hi = rec["tgt"][1]
    R = prod.path(list(S), n, A, D)["R"]
    a_hi = min(a_hi, R.shape[0]); Dc = D - Q - 1; Lam = 2 * Q + 8 * m; ov_min = Q + m
    out = dict(i=i, S1=S, n=n, Q=Q, q=q, m=m, A=A, D=D, rows=[a_lo, a_hi])
    cnt = np.zeros(D - Q, dtype=np.int16)
    for a in range(a_lo - m + 1, a_lo): cnt += (R[a, :D - Q] != R[a, Q:D])
    tailseq = []; runobs = {}; succ = {}; prev = None; clipped = 0
    for a in range(a_lo, a_hi):                      # same strip / run / state conventions as fa96.py
        cnt += (R[a, :D - Q] != R[a, Q:D])
        if a - m >= a_lo - m + 1: cnt -= (R[a - m, :D - Q] != R[a - m, Q:D])
        idx = np.flatnonzero(cnt[:Dc] > 0)
        E = int(idx[-1]) + 1 if len(idx) else m
        if E + 3 * Q > Dc: clipped += 1
        iv = []
        if len(idx):
            for k in np.flatnonzero(np.diff(idx) > Lam - Q + 1):
                g0 = int(idx[k]) + 1; g1 = int(idx[k + 1])
                if g0 >= m and g1 - g0 > Lam - Q: iv.append((g0, g1))
        iv.append((E, Dc)); cur = []
        for j, (g0, g1) in enumerate(iv):
            x = -(-g0 // Q) * Q
            kb = R[a - m + 1:a + 1, x:x + Q].tobytes(); cur.append((g0, g1, kb, j == len(iv) - 1))
            if j < len(iv) - 1: runobs[kb] = runobs.get(kb, 0) + 1
        tailseq.append(cur[-1][2])
        if prev:
            for (h0, h1, pk, pt) in prev:
                for (g0, g1, kb, tl) in cur:
                    if min(g1, h1) - max(g0, h0) >= ov_min:
                        succ.setdefault(pk, {}); succ[pk][kb] = succ[pk].get(kb, 0) + 1
        prev = cur
    out["rows_edge_clipped"] = clipped
    out["fd_states_with_successor"] = len(succ); out["fd_conflicts"] = sum(1 for v in succ.values() if len(v) > 1)
    G = Graph(S, n, m, Q)
    tstates = list(dict.fromkeys(tailseq)); rstates = list(runobs)
    tk = [tstates.index(k) for k in tailseq]
    out["tail_period_keys"] = next((p for p in range(1, 400) if tk[p:] == tk[:-p]), None)
    known = set(tstates)                                # on the observed tail cycle, hence viable
    per = out["tail_period_keys"]                       # the same torus check on the observed far field (sanity)
    out["far_field_rule_violations_on_torus"] = G.torus_check(tailseq[:per]) if per else None
    out.update(tail_states=len(tstates), run_states=len(rstates))
    def report(states, kind):
        rows = []; hist = {}
        for kb in states:
            nb = G.succ(kb); obs = list(succ.get(kb, {})); hist[len(nb)] = hist.get(len(nb), 0) + 1
            if len(nb) == 1 and obs == nb: continue
            pi = np.frombuffer(kb, dtype=np.uint8).reshape(m, Q)
            sols, _ = solutions(pi, S, n, m, Q); bas = basins(pi, S, n, m, Q)
            mask = (1 << m) - 1
            def win(r):                                 # window of solution r at column phase 0: bits rho(-1), ..., rho(-m)
                w = 0
                for j in range(1, m + 1): w |= int(r[(-j) % Q]) << (j - 1)
                return w
            r = dict(kind=kind, n_cont=len(nb), observed=len(obs), observed_is_cont=[int(k in nb) for k in obs], conts=[])
            for k, sol in zip(nb, sols):
                c = dict(taken=int(k in obs), basin_windows=bas.get(win(sol), 0))
                if k not in obs:
                    c["level_sizes"] = G.levels(k); c["infinite_path"] = G.find_cycle(k, known)
                r["conts"].append(c)
            r["basin_total"] = sum(bas.values()); r["basin_other"] = sum(bas.values()) - sum(c["basin_windows"] for c in r["conts"])
            rows.append(r)
        return rows, {str(k): v for k, v in sorted(hist.items())}
    out["tail_detail"], out["tail_n_cont_hist"] = report(tstates, "tail")
    out["run_detail"], out["run_n_cont_hist"] = report(rstates, "run")
    out["uv_fails_tail"] = sum(1 for r in out["tail_detail"] for c in r["conts"]
                               if not c["taken"] and c.get("infinite_path") and c["infinite_path"]["kind"] != "dead")
    out["graph_states_explored"] = len(G.out); out["cpu"] = round(time.process_time() - t0, 1)
    return out


if __name__ == "__main__":
    i = int(sys.argv[1]); rf = sys.argv[2] if len(sys.argv) > 2 else None
    print(json.dumps(run(i, rf)))
