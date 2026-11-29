#!/usr/bin/env python3
"""bridge92.py : T92 table-level test of the 2D bridge (BRIDGE92.md s4, s6). Read-only use of prod.py, win.py, gen.py.
Run from the repo root (one wall per process):
  nice .venv/bin/python -I m11/t92_bridge/bridge92.py wall i [A D]        (i = index in ff.walls())
  nice .venv/bin/python -I m11/t92_bridge/bridge92.py one 1,2,5,6,12 5 [A D]
Prints one JSON line; writes nothing.

Objects. mu(a) exact row preperiod, Mb its running max from aF; record rows r_0 < r_1 < ... (jumps of Mb).
Q = win.bestQ2 (as asim.py). L = least EQ lag (gen.eq_test). K = k*L, k least such that for every late record i
row(r_{i+K}) = Ins(row(r_i); B) exactly, B = Mb(r_{i+K}) - Mb(r_i) (one constant, a multiple of Q).
ins(x, y, B): d0 = least d with y(e+B) = x(e) for all e in [d0, D-B); c = first d with y(d) != x(d);
  valid iff c >= d0 + Q + 1 and y(d) = y(d+Q) for d in [d0, d0+B+1).   (This is y = Ins(x; d0, d0+1, B).)
Main test, source super-round = records i_s .. i_s+K, target = the next K records. For a source row a in the
record gap [r_i, r_{i+1}) every shift D in [r_{i+K}-r_i, r_{i+1+K}-r_{i+1}] is tried; D is valid if ins(row a, row a+D, B).
Reported: rows with no valid shift (none), target rows not hit by any valid pair (uncovered), rows where the least
valid shift >= the running shift does not exist (nonmono), per-gap list of the greedy shift increments, their total
(prediction: c of EQ = Theta_a for a full super-round), and a control with the lag K - L (or K + L if k = 1).
Guard (C5): Mb = running max of E_a = max(mu[a-m+1..a]) and mu(a) = E_a at every jump row."""
import sys, os, json, time
import numpy as np
H = os.path.dirname(os.path.abspath(__file__))
for p in ("t37_product", "t57_converse", "t81_as"):
    sys.path.insert(0, os.path.join(H, "..", p))
import prod, win, gen
C = prod.C


def ins_ok(x, y, B, Q):
    D = len(x)
    mm = np.flatnonzero(y[B:] != x[:D - B])
    d0 = int(mm[-1]) + 1 if len(mm) else 0
    df = np.flatnonzero(y != x)
    c = int(df[0]) if len(df) else D
    if c < d0 + Q + 1 or d0 + B + 1 + Q > D: return False
    return not (y[d0:d0 + B + 1] ^ y[d0 + Q:d0 + B + 1 + Q]).any()


def sweep(R, ar, i_s, K, B, Q, D):
    """source rows [ar[i_s], ar[i_s+K]); returns dict of counts."""
    lo_t, hi_t = ar[i_s + K], ar[i_s + 2 * K]
    hit = np.zeros(hi_t - lo_t, dtype=bool)
    none = nonmono = rows = 0; gaps = []; tot = 0; multi = 0
    for i in range(i_s, i_s + K):
        d_lo = ar[i + K] - ar[i]; d_hi = ar[i + 1 + K] - ar[i + 1]
        if d_hi < d_lo: return dict(bad_order=i - i_s)
        cur = d_lo; incs = []
        for a in range(ar[i], ar[i + 1]):
            rows += 1; x = R[a]
            cand = np.flatnonzero((R[a + d_lo:a + d_hi + 1, :Q + 1] == x[:Q + 1]).all(axis=1)
                                  & (R[a + d_lo:a + d_hi + 1, D - Q:] == x[D - B - Q:D - B]).all(axis=1))
            V = [d_lo + int(j) for j in cand if ins_ok(x, R[a + d_lo + int(j)], B, Q)]
            if not V: none += 1; continue
            if len(V) > 1: multi += 1
            for v in V:
                if lo_t <= a + v < hi_t: hit[a + v - lo_t] = True
            w = [v for v in V if v >= cur]
            if not w: nonmono += 1; continue
            if w[0] > cur: incs.append(w[0] - cur); cur = w[0]
        if cur != d_hi: incs.append(("end_gap", d_hi - cur))
        gaps.append(incs); tot += d_hi - d_lo
    flat = [x for g in gaps for x in g if not isinstance(x, tuple)]
    return dict(rows=rows, none=none, nonmono=nonmono, uncovered=int((~hit).sum()), targets=int(len(hit)),
                rows_multi_valid=multi, shift_total=tot, incs_per_gap=gaps, max_incs_in_gap=max(len(g) for g in gaps),
                end_gap=sum(1 for g in gaps for x in g if isinstance(x, tuple)), inc_values=sorted(set(flat)))


def run(S, n, A, D, Qmax=1260):
    t0 = time.process_time()
    pp = prod.path(S, n, A, D); m = pp["m"]; R = pp["R"]; mu = pp["mu"]; P = pp["P"]; aF = pp["aF"]
    o = dict(S1=sorted(S), n=n, A=A, D=D, P=P, q=pp["q"], m=m)
    if not pp["q"]: o["cls"] = "window"; return o
    Qmax = min(Qmax, D // 6)
    Mb = 0; Acut = min(pp["Ac"], len(mu)); recs = []; guard = 0
    for a in range(aF, Acut):
        if mu[a] > Mb:
            if a > aF:
                recs.append((a, int(mu[a] - Mb), int(mu[a])))
                if a >= aF + m and max(mu[a - m + 1:a + 1]) != mu[a]: guard += 1
            Mb = mu[a]
        if Mb + 2 * Qmax + 200 >= D: Acut = a; break
    recs = [r for r in recs if r[0] < Acut]
    # C5 guard: running max of E equals Mb (rows a >= aF + m - 1, both maxima taken from aF)
    mua = np.array(mu[aF:Acut], dtype=np.int64); rm = np.maximum.accumulate(mua)
    E = np.array([mua[max(0, j - m + 1):j + 1].max() for j in range(len(mua))]); guard += int((np.maximum.accumulate(E) != rm).sum())
    o["guard_C5"] = guard; o["max_Mb_minus_E_last_half"] = int((rm - E)[len(E) // 2:].max()); o["max_Mb_minus_mu_last_half"] = int((rm - mua)[len(E) // 2:].max())
    a0 = max(aF, m) + m; rows = np.linspace(a0 + (Acut - a0) // 2, Acut - 1, 40).astype(int)
    cov, Q = win.bestQ2(R, mu, P, rows, Mb, Qmax)
    o.update(Q=Q, Qcov=round(cov, 3), Acut=Acut, Mb=int(Mb), n_rec=len(recs))
    eq = None
    for L in range(1, min(400, len(recs) // 4) + 1):
        eq = gen.eq_test(recs, L)
        if eq: break
    if not eq: o["cls"] = "no_eq"; return o
    L = eq["L"]; o["eq"] = dict(L=L, i0=eq["i0"], c=eq["c"], B=eq["B"], const=eq["const"])
    ar = [r[0] for r in recs]; mb = [r[2] for r in recs]; N = len(recs)
    # least k with exact insertion at the late record rows
    kfound = None
    for k in range(1, 41):
        K = k * L
        idx = range(max(eq["i0"], N // 2), N - K)
        if len(idx) < L + 1 or N < 2 * K + 2: break
        Bs = set(mb[i + K] - mb[i] for i in idx)
        if len(Bs) != 1: continue
        B = Bs.pop()
        if B % Q or B <= 0: continue
        if all(ins_ok(R[ar[i]], R[ar[i + K]], B, Q) for i in idx): kfound = k; break
    if not kfound: o["cls"] = "no_k"; o["cpu"] = round(time.process_time() - t0, 1); return o
    k = kfound; K = k * L
    i_s = N - 2 * K - 1
    o.update(k=k, K=K, B=B, Bq=B // Q, i_s=i_s, src=[ar[i_s], ar[i_s + K]], tgt=[ar[i_s + K], ar[i_s + 2 * K]],
             Theta_a_pred=eq["c"] * k * k)
    o["main"] = sweep(R, ar, i_s, K, B, Q, D)
    # an earlier super-round too, if it fits in the late half
    if i_s - K >= max(eq["i0"], 0): o["main_prev"] = {kk: vv for kk, vv in sweep(R, ar, i_s - K, K, B, Q, D).items() if kk != "incs_per_gap"}
    # control: a lag that is not a super-round
    Kc = K - L if k > 1 else K + L
    if N - 2 * Kc - 1 >= 0 and N - 2 * Kc - 1 + 2 * Kc < N:
        ic = min(i_s, N - 2 * Kc - 1)
        c = sweep(R, ar, ic, Kc, B, Q, D); o["control"] = dict(lag=Kc, **{kk: vv for kk, vv in c.items() if kk in ("rows", "none", "uncovered", "targets", "bad_order")})
    o["cpu"] = round(time.process_time() - t0, 1)
    return o


if __name__ == "__main__":
    g = sys.argv[1]
    if g == "one":
        S = [int(x) for x in sys.argv[2].split(",")]; n = int(sys.argv[3]); r = [int(x) for x in sys.argv[4:]]
    else:
        S, n = C.ff.walls()[int(sys.argv[2])]; r = [int(x) for x in sys.argv[3:]]
    A, D = (r + [110000, 7000][len(r):])[:2]
    o = run(list(S), n, A, D)
    if g != "one": o["i"] = int(sys.argv[2])
    print(json.dumps(o))
