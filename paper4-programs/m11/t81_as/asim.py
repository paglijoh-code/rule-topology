#!/usr/bin/env python3
"""asim.py : T81 threshold-machine check on table strips (AS.md s5, s8).
Run from the repo root:
  nice .venv/bin/python -I m11/t81_as/asim.py walls|negs i0 i1 [A D LamQ]   (appends out_asim_<g>.jsonl)
  nice .venv/bin/python -I m11/t81_as/asim.py one 1,2,5,6 5 [A D LamQ]
Strip(a) = rows a-m+1..a. Q from win.bestQ2 (Qmax = min(1260, D//6)); Lam = LamQ*Q + 8m if Q <= 400, else Q + 8m. A column d is clean if all m rows have x(d) = x(d+Q). Every maximal clean
run at d >= m longer than Lam = LamQ*Q + 8m is shortened by a multiple r_i*Q of columns to length in (Lam-Q, Lam];
the strip is cut Q+m columns past its last defect. class(a) = hash of the reduced strip; t(a) = (r_1, r_2, ...),
one entry per clean run whose reduced length lies in (Lam-Q, Lam] (r_i = 0 if it was not shortened).
Checks:
 (DET) (class(a), min(t(a), cap)) -> class(a+1) is a function on the rows a >= a0, for cap = 0, 1, 2 (conflicts
       counted; Theorem T predicts 0 for cap >= 1 when Lam exceeds the transients, and conflicts for cap = 0);
       det_conflicts is the cap = 1 count. dt_conflicts: t(a+1) - t(a) not a function of (class, min(t,1)) on rows
       where the number of shortened runs does not change;
 (FIN) number of distinct classes first seen in each quarter of the row range (a finite class set predicts -> 0);
 (GAPS) histogram of the number of long runs per row (number of counters in use);
 (REC) with L from the EQ test of t57 gen.py on the record rows a_i: least k <= 2Q with class(a_{i+kL}) = class(a_i)
       for every record i in the last half; then t(a_{i+kL}) - t(a_i) per phase i mod kL (dt_values = phases means
       one constant vector per phase; dt_sum = total number of Q-blocks added per kL records)."""
import sys, os, json, time, hashlib
import numpy as np
H = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, H); sys.path.insert(0, os.path.join(H, "..", "t37_product")); sys.path.insert(0, os.path.join(H, "..", "t57_converse"))
import prod, win, gen
C = prod.C

def reduce_strip(st, cl, Q, Lam, m):
    """st: m x W bool; cl: W bool (clean columns). Returns (digest, counters)."""
    W = len(cl); nd = np.flatnonzero(~cl)
    E = int(nd[-1]) + 1 if len(nd) else 0
    lim = min(W, E + Q + m)
    e = np.flatnonzero(np.diff(np.concatenate([[0], cl[:E].view(np.int8), [0]])))
    keep = np.ones(lim, dtype=bool); t = []
    for i in range(0, len(e), 2):
        g0, g1 = int(e[i]), int(e[i + 1])
        if g0 < m: g0 = m
        if g1 - g0 > Lam:
            r = -((Lam - (g1 - g0)) // Q); keep[g0:g0 + r * Q] = False; t.append(r)
        elif g1 - g0 > Lam - Q: t.append(0)          # a long run that needs no shortening: counter 0
    red = st[:, :lim][:, keep]
    return hashlib.blake2b(np.packbits(red).tobytes() + bytes([red.shape[1] % 251]), digest_size=8).digest(), tuple(t)

def run(S, n, A, D, LamQ=3, Qmax=1260):
    t0 = time.process_time()
    pp = prod.path(S, n, A, D); m = pp["m"]; R = pp["R"]; mu = pp["mu"]; P = pp["P"]; aF = pp["aF"]
    o = dict(S1=sorted(S), n=n, A=A, D=D, P=P, q=pp["q"], m=m)
    if not pp["q"]: o["cls"] = "window"; return o
    Qmax = min(Qmax, D // 6)
    Mb = 0; Acut = min(pp["Ac"], len(mu)); recs = []
    for a in range(aF, Acut):
        if mu[a] > Mb:
            if a > aF: recs.append((a, int(mu[a] - Mb), int(mu[a])))
            Mb = mu[a]
        if Mb + 2 * Qmax + 200 >= D: Acut = a; break
    recs = [r for r in recs if r[0] < Acut]
    a0 = max(aF, m) + m; rows = np.linspace(a0 + (Acut - a0) // 2, Acut - 1, 40).astype(int)
    cov, Q = win.bestQ2(R, mu, P, rows, Mb, Qmax); Lam = (LamQ if Q <= 400 else 1) * Q + 8 * m
    o.update(Q=Q, Qcov=round(cov, 3), Lam=Lam, Acut=Acut, Mb=int(Mb), n_rec=len(recs))
    cls = {}; first = []; ids = np.zeros(Acut, dtype=np.int64); ts = {}; ng = []
    CAPS = (0, 1, 2); nxt = [dict() for _ in CAPS]; conf = [[] for _ in CAPS]; dtm = {}; dtconf = 0
    prev = None
    for a in range(a0, Acut):
        cl = ~(R[a - m + 1:a + 1, :D - Q] ^ R[a - m + 1:a + 1, Q:]).any(axis=0)     # clean columns
        h, t = reduce_strip(R[a - m + 1:a + 1, :D - Q], cl, Q, Lam, m)
        k = cls.get(h)
        if k is None: k = cls[h] = len(cls); first.append(a)
        ids[a] = k; ts[a] = t; ng.append(len(t))
        if prev is not None:
            pk, pt = prev
            for j, cap in enumerate(CAPS):
                key = (pk, tuple(min(x, cap) for x in pt))
                w = nxt[j].get(key)
                if w is None: nxt[j][key] = k
                elif w != k: conf[j].append(a)
            if len(pt) == len(t):
                key = (pk, tuple(min(x, 1) for x in pt)); d = tuple(y - x for x, y in zip(pt, t))
                w = dtm.get(key)
                if w is None: dtm[key] = d
                elif w != d: dtconf += 1
        prev = (k, t)
    confrows = conf[1]; conflicts = len(confrows)
    L4 = [a0 + (Acut - a0) * i // 4 for i in range(5)]
    o["classes"] = len(cls); o["new_per_quarter"] = [sum(1 for f in first if L4[i] <= f < L4[i + 1]) for i in range(4)]
    o["det_conflicts"] = conflicts; o["rows"] = Acut - a0
    o["conflicts_by_cap"] = {str(c): len(x) for c, x in zip(CAPS, conf)}; o["dt_conflicts"] = dtconf
    o["conf_per_quarter"] = [sum(1 for f in confrows if L4[i] <= f < L4[i + 1]) for i in range(4)]; o["conf_first"] = confrows[:6]
    o["gap_hist_last_half"] = np.bincount(np.array(ng[len(ng) // 2:]), minlength=1).tolist()
    # record rows
    eq = None
    for L in range(1, min(400, len(recs) // 4) + 1):
        eq = gen.eq_test(recs, L)
        if eq: break
    o["eq"] = eq and dict(L=eq["L"], i0=eq["i0"], const=eq["const"], gens=eq["gens_checked"])
    if eq:
        L = eq["L"]; i0 = eq["i0"]; ar = [r[0] for r in recs]
        best = None
        for k in range(1, 2 * Q + 1):
            idx = [i for i in range(max(i0, len(recs) // 2), len(recs) - k * L) if ar[i] >= a0]
            if len(idx) < L: break
            same = sum(1 for i in idx if ids[ar[i + k * L]] == ids[ar[i]])
            if same == len(idx):
                dts = set()
                for i in idx:
                    ta, tb = ts[ar[i]], ts[ar[i + k * L]]
                    dts.add((i % (k * L), tuple(y - x for x, y in zip(ta, tb))))
                best = dict(k=k, pairs=len(idx), same_class=same, phases=len(set(d[0] for d in dts)), dt_values=len(dts),
                            dt_sum=sorted(set(sum(d[1]) for d in dts)))
                break
        o["rec"] = best or dict(k=None)
    o["cpu"] = round(time.process_time() - t0, 1)
    return o

if __name__ == "__main__":
    g = sys.argv[1]
    if g == "one":
        S = [int(x) for x in sys.argv[2].split(",")]; n = int(sys.argv[3]); r = [int(x) for x in sys.argv[4:]]
        print(json.dumps(run(S, n, *(r + [110000, 7000, 2][len(r):]))))
    else:
        i0, i1 = int(sys.argv[2]), int(sys.argv[3]); r = [int(x) for x in sys.argv[4:]]
        A, D, LamQ = (r + [110000, 7000, 2][len(r):])
        Lst = C.ff.walls() if g == "walls" else C.ff.negs()
        with open(os.path.join(H, "out_asim_%s.jsonl" % g), "a") as f:
            for i in range(i0, i1):
                o = run(Lst[i][0], Lst[i][1], A, D, LamQ); o["i"] = i
                f.write(json.dumps(o) + "\n"); f.flush(); print(json.dumps(o), flush=True)
