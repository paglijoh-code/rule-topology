#!/usr/bin/env python3
"""fa96.py : T96 table-level tests of (SY), (FD) and (FA) on one wall (FA.md s5). Read-only use of prod.py
(t37_product) and of m11/t92_bridge/out_bridge92.jsonl (Q and the two super-rounds of T92).
Run from the repo root, one wall per process:
  nice .venv/bin/python -I m11/t96_fa/fa96.py i [W_in_units_of_Q [PA_forced_or_0 [recfile]]]  >> m11/t96_fa/out_fa96.jsonl
  (recfile: a one-line bridge92.py output to take A, D, Q, q and the row range from, e.g. the desk runs of T92.)
Prints one JSON line; writes nothing.

Objects (rows a in [src0, tgt1) of T92, columns d < Dc = D - Q - 1, Lam = 2Q + 8m as in AS.md s4 remark 2).
 strip S_a = rows a-m+1..a; defect column: some strip row has R(d) != R(d+Q). E = 1 + last defect.
 long run = maximal defect-free [g0,g1) inside [m,E) with g1 - g0 > Lam - Q; the tail is [E, Dc).
 state of a run or of the tail = the m x Q block of the strip on [x, x+Q), x = least multiple of Q that is >= g0.
 (SY) for a state pi: forcing g(d) = [n !| d] prod_s (1 - pi_{row a+1-s}(d+s)); the in-row recursion
   rho(d) = g(d) prod_s (1 - rho(d-s)) is run from all 2^m windows at d = 0; SY holds if they merge (steps = L).
   Then F(pi) = the unique Q-periodic solution, and the predicted next state is (rows 2..m of pi, F(pi)).
 states_tail / states_run / states_run_not_tail: numbers of distinct states seen in tails, in long runs, and in
   long runs but in no tail (0 means every face field seen is a far-field state).
 descendant of a run at row a+1: every run (or the tail) of S_{a+1} that meets it in >= Q + m columns.
 (FD): each state has one successor state over all observations. sy_bad: observed successor != SY prediction.
 P_A = lcm(q, lengths of the cycles of the observed successor map), unless forced.
 (FA) test at lag P_A, margin W: for runs r of S_a and r' of S_{a+P_A} (tail included) compare R_a and R_{a+P_A}
   on [max(g0,g0')+W, min(g1,g1')-W) (no right margin for a tail). Cells are counted by kind:
   same (r' carries the face id of r), cross (two runs with different ids), tail (both tails), runtail (one of each).
   Face ids: a run of S_{a+1} inherits the id of the run of S_a it overlaps most (>= Q + m), else gets a new id.
"""
import sys, os, json, time
from math import gcd
import numpy as np
H = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(H, "..", "t37_product"))
import prod
C = prod.C


def sy(pi, S, n, m, Q, jmax=8):
    """pi: m x Q uint8, rows a-m+1..a, column residues 0..Q-1. Returns (L or None, n_left, F(pi) or None)."""
    g = np.ones(Q, dtype=np.int64)
    for d in range(Q):
        if d % n == 0: g[d] = 0; continue
        for s in S:
            if pi[m - s, (d + s) % Q]: g[d] = 0; break
    mask = sum(1 << (s - 1) for s in S); full = (1 << m) - 1
    cur = np.arange(1 << m, dtype=np.int64); L = None
    for t in range(jmax * Q):
        bit = g[t % Q] * ((cur & mask) == 0)
        cur = np.unique(((cur << 1) | bit) & full)
        if len(cur) == 1: L = t + 1; break
    if L is None:
        # Q-periodic solutions = windows at a period boundary fixed by one more period
        t = jmax * Q; c2 = cur.copy()
        for u in range(Q):
            bit = g[(t + u) % Q] * ((c2 & mask) == 0); c2 = ((c2 << 1) | bit) & full
        sols = []
        for st in [int(x) for x in cur[c2 == cur]]:
            o = np.zeros(Q, dtype=np.uint8)
            for u in range(Q):
                bit = int(g[(t + u) % Q]) * int((st & mask) == 0); o[(t + u) % Q] = bit; st = ((st << 1) | bit) & full
            sols.append(o)
        return None, int(len(cur)), sols
    st = int(cur[0]); t = L; out = np.zeros(Q, dtype=np.uint8)
    for _ in range(Q):
        bit = int(g[t % Q]) * int((st & mask) == 0)
        out[t % Q] = bit; st = ((st << 1) | bit) & full; t += 1
    return L, 1, out


def run(i, Wq=2.0, PA_forced=None, recfile=None):
    t0 = time.process_time()
    rec = None
    for ln in open(recfile or os.path.join(H, "..", "t92_bridge", "out_bridge92.jsonl")):
        o = json.loads(ln)
        if recfile or (o.get("i") == i and o["D"] == 7000): rec = o
    A = rec["A"]; D = rec["D"]
    S, n = C.ff.walls()[i]; S = sorted(S); m = S[-1]
    Q = rec["Q"]; q = rec["q"]; a_lo = rec["src"][0]; a_hi = rec["tgt"][1]
    pp = prod.path(list(S), n, A, D); R = pp["R"]
    a_hi = min(a_hi, R.shape[0]); Dc = D - Q - 1; Lam = 2 * Q + 8 * m; ov_min = Q + m
    out = dict(i=i, S1=S, n=n, Q=Q, q=q, m=m, rows=[a_lo, a_hi], Lam=Lam)
    cnt = np.zeros(D - Q, dtype=np.int16)
    for a in range(a_lo - m + 1, a_lo):
        cnt += (R[a, :D - Q] != R[a, Q:D])
    keys = {}; kstate = []; succ = {}; info = []   # info[a - a_lo] = list of (g0, g1, face id, key id); tail last, id 0
    nid = 1; prev = None; clipped = 0; maxE = 0; nruns_hist = {}
    for a in range(a_lo, a_hi):
        cnt += (R[a, :D - Q] != R[a, Q:D])
        if a - m >= 0 and a - m >= a_lo - m + 1: cnt -= (R[a - m, :D - Q] != R[a - m, Q:D])
        idx = np.flatnonzero(cnt[:Dc] > 0)
        E = int(idx[-1]) + 1 if len(idx) else m
        maxE = max(maxE, E)
        if E + 3 * Q > Dc: clipped += 1
        iv = []
        if len(idx):
            gaps = np.flatnonzero(np.diff(idx) > Lam - Q + 1)
            for k in gaps:
                g0 = int(idx[k]) + 1; g1 = int(idx[k + 1])
                if g0 >= m and g1 - g0 > Lam - Q: iv.append((g0, g1))
        iv.append((E, Dc))
        cur = []
        for j, (g0, g1) in enumerate(iv):
            x = -(-g0 // Q) * Q
            kb = R[a - m + 1:a + 1, x:x + Q].tobytes()
            kid = keys.get(kb)
            if kid is None:
                kid = keys[kb] = len(kstate); kstate.append(kb)
            tail = j == len(iv) - 1
            fid = 0
            if not tail:
                best = 0; fid = None
                if prev:
                    for (h0, h1, pf, pk) in prev[:-1]:
                        ov = min(g1, h1) - max(g0, h0)
                        if ov >= ov_min and ov > best: best = ov; fid = pf
                if fid is None: fid = nid; nid += 1
            cur.append((g0, g1, fid, kid))
        if prev:
            for (h0, h1, pf, pk) in prev:
                for (g0, g1, fid, kid) in cur:
                    if min(g1, h1) - max(g0, h0) >= ov_min:
                        succ.setdefault(pk, {}); succ[pk][kid] = succ[pk].get(kid, 0) + 1
        nruns_hist[len(iv) - 1] = nruns_hist.get(len(iv) - 1, 0) + 1
        info.append(cur); prev = cur
    out.update(n_states=len(kstate), n_faces=nid - 1, maxE=maxE, rows_edge_clipped=clipped,
               long_runs_per_row={str(k): v for k, v in sorted(nruns_hist.items())})
    # (FD)
    conf = [k for k, v in succ.items() if len(v) > 1]
    out["fd_states_with_successor"] = len(succ); out["fd_conflicts"] = len(conf)
    out["fd_conflict_obs"] = sum(sum(sorted(succ[k].values())[:-1]) for k in conf)
    # (SY)
    Ls = []; nosy = 0; nosy_left = []; pred = {}; fail_info = []
    for kid, kb in enumerate(kstate):
        pi = np.frombuffer(kb, dtype=np.uint8).reshape(m, Q)
        L, left, F = sy(pi, S, n, m, Q)
        if L is None:
            nosy += 1; nosy_left.append(left)
            obs = [np.frombuffer(kstate[k2], dtype=np.uint8).reshape(m, Q)[-1] for k2 in succ.get(kid, {})]
            fail_info.append(dict(state=kid, n_periodic_solutions=len(F), observed_successors=len(obs),
                                  observed_is_solution=[int(any((o == f).all() for f in F)) for o in obs],
                                  solutions_differ_in=int((F[0] != F[1]).sum()) if len(F) == 2 else None))
            continue
        Ls.append(L)
        pred[kid] = keys.get(np.vstack([pi[1:], F[None, :]]).tobytes(), -1)
    out.update(sy_fail_states=nosy, sy_fail_setsizes=sorted(set(nosy_left))[:10], sy_L_max=max(Ls) if Ls else None,
               sy_L_over_Q_max=round(max(Ls) / Q, 3) if Ls else None)
    bad = tot = 0
    for k, v in succ.items():
        for k2, c in v.items():
            tot += c
            if k in pred and pred[k] != k2: bad += c
    out["sy_obs"] = tot; out["sy_bad"] = bad; out["sy_fail_info"] = fail_info
    # cycles of the observed successor map (majority successor)
    nxt = {k: max(v, key=v.get) for k, v in succ.items()}
    cyc = set(); seen = {}
    for k0 in nxt:
        path = []; k = k0
        while k in nxt and k not in seen:
            seen[k] = k0; path.append(k); k = nxt[k]
        if k in nxt and seen.get(k) == k0 and k in path:
            cyc.add(len(path) - path.index(k))
    out["cycle_lengths"] = sorted(cyc)
    tailk = [r[-1][3] for r in info]
    ts = set(tailk); rs = set(x[3] for r in info for x in r[:-1])
    for f in fail_info:
        f["kind"] = ("tail" if f["state"] in ts else "") + ("run" if f["state"] in rs else "")
        f["rows_seen"] = sum(1 for r in info for x in r if x[3] == f["state"])
    out["states_tail"] = len(ts); out["states_run"] = len(rs); out["states_run_not_tail"] = len(rs - ts)
    out["run_obs_state_not_tail"] = sum(1 for r in info for x in r[:-1] if x[3] not in ts)
    PA = q
    for c in cyc: PA = PA * c // gcd(PA, c)
    out["PA_from_cycles"] = PA
    if PA_forced: PA = PA_forced
    out["PA"] = PA
    # least tail period in the window (in rows), as a check on q
    tk = np.array(tailk)
    out["tail_period_keys"] = next((p for p in range(1, 400) if (tk[p:] == tk[:-p]).all()), None)
    W = int(Wq * Q) + m; out["W"] = W
    cells = dict(same=0, cross=0, tail=0, runtail=0); mism = dict(same=0, cross=0, tail=0, runtail=0)
    rows_m = dict(same=0, cross=0, tail=0, runtail=0); ex = []; minlen_bad = None
    nrow = len(info)
    if PA >= nrow: out["fa"] = "PA_exceeds_window"; out["cpu"] = round(time.process_time() - t0, 1); return out
    for r in range(nrow - PA):
        a = a_lo + r; X = R[a]; Y = R[a + PA]
        A1 = info[r]; A2 = info[r + PA]
        for j1, (g0, g1, f1, k1) in enumerate(A1):
            t1 = j1 == len(A1) - 1
            for j2, (h0, h1, f2, k2) in enumerate(A2):
                t2 = j2 == len(A2) - 1
                lo = max(g0, h0) + W
                hi = min(g1 if t1 else g1 - W, h1 if t2 else h1 - W)
                if hi <= lo: continue
                kind = "tail" if (t1 and t2) else "runtail" if (t1 or t2) else "same" if f1 == f2 else "cross"
                nb = int(np.count_nonzero(X[lo:hi] != Y[lo:hi]))
                cells[kind] += hi - lo; mism[kind] += nb
                if nb:
                    rows_m[kind] += 1
                    if kind == "same":
                        ml = min(g1 - g0, h1 - h0); minlen_bad = ml if minlen_bad is None else max(minlen_bad, ml)
                    if len(ex) < 6: ex.append(dict(a=a, kind=kind, r1=[g0, g1], r2=[h0, h1], bad=nb, n=hi - lo))
    out["fa"] = dict(pairs_rows=nrow - PA, cells=cells, mismatches=mism, rowpairs_with_mismatch=rows_m,
                     same_bad_max_runlen=minlen_bad, examples=ex)
    out["cpu"] = round(time.process_time() - t0, 1)
    return out


if __name__ == "__main__":
    i = int(sys.argv[1])
    Wq = float(sys.argv[2]) if len(sys.argv) > 2 else 2.0
    PAf = int(sys.argv[3]) if len(sys.argv) > 3 else None
    rf = sys.argv[4] if len(sys.argv) > 4 else None
    print(json.dumps(run(i, Wq, PAf or None, rf)))
