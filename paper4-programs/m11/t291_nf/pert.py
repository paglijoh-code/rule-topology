#!/usr/bin/env python3
"""pert.py : T291 perturbation-response probe (NOTES.md s3). Read-only use of m11/t37_product/prod.py (exact table,
mu) and m11/t81_as/win.py (bestQ2) as in m11/t100_nf/nf.py.
For wall i: exact table R to row A; strip Sigma_{a0} at a0 = A - C - 1; Q = bestQ2 (or given). In the longest
Q-clean run of the strip between the core and the edge, flip cells (single cells, and random patterns in a window
of width w in all m rows), evolve the TRUE rule (row form with mirror cells, AS.md (1)) for C rows on the
difference set only, and classify each perturbation:
  heal  : the difference set is empty for m consecutive rows (then it is empty forever);
  edge  : alive at row a0 + C, and its last difference row reaches the edge zone (column >= mu(row) - Q);
  core  : alive, last difference row starts left of 2m and does not reach the edge zone;
  stat  : alive, last difference row inside [2m, mu - Q) (a stationary or slow residue behind the edge).
Run from the repo root:  nice .venv/bin/python -I m11/t291_nf/pert.py i A D C [Q] [nrand] [w]"""
import sys, os, json, time
import numpy as np
H = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(H, "..", "t37_product")); sys.path.insert(0, os.path.join(H, "..", "t81_as"))
import prod, win

class Evo:
    def __init__(s, R, S, n):
        s.R = R; s.S = sorted(S); s.n = n; s.m = s.S[-1]; s.D = R.shape[1]; s.cache = {}
    def row(s, a):
        r = s.cache.get(a)
        if r is None:
            r = s.R[a].tolist(); s.cache[a] = r
            if len(s.cache) > 4000: s.cache.pop(next(iter(s.cache)))
        return r
    def val(s, diff, a, d):
        v = s.row(a)[d]
        dd = diff.get(a)
        if dd and d in dd: return dd[d]
        return v
    def step(s, diff, a):
        """compute the difference set of row a given diffs of earlier rows; returns dict or None (escape)."""
        S, m, n, D = s.S, s.m, s.n, s.D
        cand = []
        for t in S:
            dd = diff.get(a - t)
            if dd: cand.extend(c - t for c in dd)
        mirror = any(diff.get(a - k) and min(diff[a - k]) <= m for k in range(1, m + 1))
        if not cand and not mirror: return {}
        lo = 0 if mirror else max(0, min(cand)); hi = max(cand) if cand else m
        true = s.row(a); new = {}; d = lo; ok = 0
        while True:
            if d + m >= D - 1: return None
            if d % n == 0: v = 0
            else:
                v = 1
                for t in S:
                    if s.val(diff, a - t, d + t): v = 0; break
                if v:
                    for t in S:
                        if d - t >= 0:
                            x = new[d - t] if (d - t) in new else true[d - t]
                        else:
                            x = s.val(diff, a + d - t, t - d)
                        if x: v = 0; break
            if v != true[d]: new[d] = v; ok = 0
            else: ok += 1
            if d > hi and ok >= m: break
            d += 1
        return new

def clean_runs(R, a0, m, Q, W):
    st = R[a0 - m + 1:a0 + 1]
    bad = (st[:, :W] ^ st[:, Q:W + Q]).any(axis=0)
    pos = np.flatnonzero(bad)
    runs = []; prev = -1
    for p in list(pos) + [W]:
        if p - prev - 1 > 0: runs.append((prev + 1, p))
        prev = p
    return runs, pos

def clus(st, Q, W, m):
    """(delta_Q, number of clusters at spacing 2Q+8m, cluster spans) of a strip on columns < W."""
    pos = np.flatnonzero((st[:, :W] ^ st[:, Q:W + Q]).any(axis=0))
    if not len(pos): return [0, 0, []]
    br = np.flatnonzero(np.diff(pos) > 2 * Q + 8 * m)
    s_ = np.concatenate([[0], br + 1]); e_ = np.concatenate([br, [len(pos) - 1]])
    return [int(len(pos)), int(len(s_)), [[int(pos[x]), int(pos[y])] for x, y in zip(s_, e_)]]

def run(i, A, D, C, Q=None, nrand=40, w=3, seed=291):
    t0 = time.process_time()
    S, n = prod.C.ff.walls()[i][:2]
    pp = prod.path(S, n, A, D); R = pp["R"]; mu = pp["mu"]; m = pp["m"]; P = pp["P"]; aF = pp["aF"]
    a0 = A - C - 1
    if Q is None:
        Mb = int(max(mu[aF:a0 + 1])); Qmax = min(1260, D // 6)
        rows = np.linspace((aF + a0) // 2, a0, 40).astype(int)
        cov, Q = win.bestQ2(R, mu, P, rows, Mb, Qmax)
    Wd = int(max(mu[a0 - m:a0 + 1])) + 2
    runs, pos = clean_runs(R, a0, m, Q, Wd)
    runs = [(max(int(r[0]), 2 * m), int(r[1])) for r in runs if r[1] - max(r[0], 2 * m) > 0]
    lo_, hi_ = max(runs, key=lambda r: r[1] - r[0])
    ev = Evo(R, S, n)
    # sanity: recompute 3 rows fully with an empty diff, forcing a start at 0
    bad = 0
    for a in (a0 - 5, a0, a0 + 7):
        fake = {a - m - 50: {0: int(R[a - m - 50][0])}}  # no real difference; forces nothing
        true = R[a].tolist(); row = []
        for d in range(0, min(D - m - 2, Wd + 3 * Q)):
            if d % n == 0: v = 0
            else:
                v = 1
                for t in S:
                    if R[a - t][d + t]: v = 0; break
                if v:
                    for t in S:
                        x = row[d - t] if d - t >= 0 else R[a + d - t][t - d]
                        if x: v = 0; break
            row.append(v)
        bad += sum(1 for d, v in enumerate(row) if v != true[d])
    rng = np.random.default_rng(seed)
    L = hi_ - lo_
    cols = [lo_ + L * k // 9 for k in range(1, 9)]
    perts = []
    for c in cols:
        for k in range(m):
            perts.append(("cell", {a0 - k: {c: 1 - int(R[a0 - k][c])}}))
    for _ in range(nrand):
        mg = min(Q, max(1, (L - w) // 3)); c = int(rng.integers(lo_ + mg, hi_ - mg - w))
        pat = rng.integers(0, 2, size=(m, w)).astype(bool)
        if not pat.any(): pat[0, 0] = True
        dg = {}
        for k in range(m):
            for j in range(w):
                if pat[k, j]: dg.setdefault(a0 - k, {})[c + j] = 1 - int(R[a0 - k][c + j])
        perts.append(("rand", dg))
    out = []; cnt = {}
    for kind, dg in perts:
        diff = {a: dict(v) for a, v in dg.items()}
        c0 = min(min(v) for v in diff.values())
        empty = 0; t_heal = None; reached_edge = False; reached_core = False; maxw = 0; esc = False
        lastspan = None; track = []
        for a in range(a0 + 1, a0 + C + 1):
            nd = ev.step(diff, a)
            if nd is None: esc = True; break
            if nd: diff[a] = nd
            diff.pop(a - m - 1, None)
            if nd:
                empty = 0; lo, hi = min(nd), max(nd); lastspan = (a, lo, hi)
                if (a - a0) % 500 == 0: track.append((a - a0, lo, hi, int(mu[a])))
                maxw = max(maxw, hi - lo + 1)
                if hi >= mu[a] - Q: reached_edge = True
                if lo < 2 * m: reached_core = True
            else:
                empty += 1
                if empty >= m: t_heal = a - m - a0; break
        cmp = None
        if t_heal is None and not esc:
            ae = a0 + C
            st = R[ae - m + 1:ae + 1].copy()
            for k in range(m):
                for d_, v_ in diff.get(ae - k, {}).items():
                    if d_ < st.shape[1]: st[m - 1 - k, d_] = v_
            Wq = min(st.shape[1] - Q, int(mu[ae]) + 2 * Q + 2 * m)
            cmp = [clus(R[ae - m + 1:ae + 1], Q, Wq, m), clus(st, Q, Wq, m)]
        if esc: cls = "escape"
        elif t_heal is not None: cls = "heal"
        elif lastspan[2] >= mu[lastspan[0]] - Q: cls = "edge"
        elif lastspan[1] < 2 * m: cls = "core"
        else: cls = "stat"
        cnt[kind + ":" + cls] = cnt.get(kind + ":" + cls, 0) + 1
        out.append(dict(kind=kind, c0=c0, cls=cls, t_heal=t_heal, maxw=maxw, edge_hit=reached_edge, core_hit=reached_core, last=lastspan, cmp_true_pert=cmp, track=track, mu_last=int(mu[lastspan[0]]) if lastspan else None))
    heals = [o["t_heal"] for o in out if o["t_heal"] is not None]
    o = dict(i=i, S1=sorted(S), n=n, m=m, A=A, D=D, C=C, a0=a0, Q=Q, P=P, mu_a0=int(mu[a0]), run=[int(lo_), int(hi_)],
             n_defect_cols=int(len(pos)), sanity_bad=bad, counts=cnt,
             t_heal_max=max(heals) if heals else None, t_heal_mean=round(float(np.mean(heals)), 1) if heals else None,
             maxw_heal=max([o_["maxw"] for o_ in out if o_["cls"] == "heal"] or [0]),
             nonheal=[o_ for o_ in out if o_["cls"] != "heal"][:6], newcl_cases=[o_ for o_ in out if o_.get('cmp_true_pert') and o_['cmp_true_pert'][1][1] > o_['cmp_true_pert'][0][1]][:8], newclusters=sum(1 for o_ in out if o_.get('cmp_true_pert') and o_['cmp_true_pert'][1][1] > o_['cmp_true_pert'][0][1]), dmax_delta=max([o_['cmp_true_pert'][1][0]-o_['cmp_true_pert'][0][0] for o_ in out if o_.get('cmp_true_pert')] or [0]), cpu=round(time.process_time() - t0, 1))
    return o

if __name__ == "__main__":
    i = int(sys.argv[1]); A = int(sys.argv[2]); D = int(sys.argv[3]); C = int(sys.argv[4])
    Q = int(sys.argv[5]) if len(sys.argv) > 5 and sys.argv[5] != "-" else None
    nr = int(sys.argv[6]) if len(sys.argv) > 6 else 40; w = int(sys.argv[7]) if len(sys.argv) > 7 else 3
    o = run(i, A, D, C, Q, nr, w)
    with open(os.path.join(H, "out_pert.jsonl"), "a") as f: f.write(json.dumps(o) + "\n")
    print(json.dumps(o))
