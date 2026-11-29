#!/usr/bin/env python3
"""scan.py : T292. Streaming version of m11/t100_nf/nf.py: delta_Q(a), defect clusters and widths on a wall at sampled
rows, up to A rows, without holding the table. Read-only use of m11/t37_product/prod.py (-> corner.py, ff.py).
The table is swept along anti-diagonals t = a + b as in ff.table, but only on the cells the rows <= A, d < D depend on
(a >= t-A-D), and each row is handed over as soon as it is complete (t = 2a + D - 1). Per row: exact tail and mu(a)
as corner.tails / prod.exact_mu (certificate loop, cumsum instead of convolve), kept in a ring of m rows; at every
STEP-th row a >= a0 = max(aF, m) + m the strip rows a-m+1..a gives
  delta_Q(a) = #{d < W : some strip row has x(d) != x(d+Q)},  W = Mbar(a) + 60  (no defect lies above the running max
  of mu, Q being a multiple of P), clusters at spacing Lam = 2Q + 8m (gap > Lam starts a new one), core width, later width.
aF and P are taken from out_nf_walls.jsonl (T100) unless given.  Stop at the first row without a tail certificate or
when Mbar + 2*Qmax + 200 >= D (as nf.py).  Output: one JSON line to out_scan.jsonl (per-eighth statistics of the rows
[a0, A+1), Mbar at eighth ends, first rows at which the cluster count reaches each value) and a small series file.
Run from the repo root:
  nice .venv/bin/python -I m11/t292_nfscan/scan.py i A Q [D=auto] [STEP=97] [--out FILE] [--qmax N]"""
import sys, os, json, time, resource
import numpy as np
H = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(H, "..", "t37_product"))
import prod
C = prod.C; lcm = C.lcm; norm = C.norm

def sweep(S, n, A, D):
    """generator of (a, row[D] bool view) for a = 0..A in order; the view is valid until the next step"""
    S = sorted(S); m = S[-1]; M = m + 1
    Y = np.zeros((M, m + A + 1), dtype=bool); a_all = np.arange(A + 1)
    forced = [((r - 2 * a_all) % n == 0) for r in range(n)]
    NB = D // 2 + 3; buf = np.zeros((NB, D), dtype=bool)
    for t in range(0, 2 * A + D):
        cur = Y[t % M]; cur[:] = False
        lo = max(0, t - A - D); hi = min(A, t)
        if lo <= hi:
            bad = forced[t % n][lo:hi + 1].copy()
            for s in S:
                row = Y[(t - s) % M]
                bad |= row[m - s + lo:m - s + hi + 1]; bad |= row[m + lo:m + hi + 1]
            np.logical_not(bad, out=cur[m + lo:m + hi + 1])
            rlo = max(0, (t - D + 2) // 2); rhi = min(A, t // 2)
            if rlo <= rhi:
                xs = a_all[rlo:rhi + 1]; buf[xs % NB, t - 2 * xs] = cur[m + rlo:m + rhi + 1]
        if (t - D + 1) % 2 == 0 and 0 <= (t - D + 1) // 2 <= A:
            a = (t - D + 1) // 2; yield a, buf[a % NB]

def scan(i, A, Q, D=None, step=97, aF=None, P=None, qmax=None, series_path=None):
    t0 = time.process_time()
    S, n = prod.C.ff.walls()[i][:2]; S = sorted(S); m = S[-1]
    ref = [json.loads(l) for l in open(os.path.join(H, "..", "t100_nf", "out_nf_walls.jsonl"))]
    ref = [o for o in ref if o["i"] == i][-1]
    aF = ref["aF"] if aF is None else aF; P = ref["P"] if P is None else P
    if D is None: D = int(1.2 * ref["Mb"] * (A / ref["A"]) ** 0.5 + 2 * Q + 400)
    qmax = Q if qmax is None else qmax
    Lam = 2 * Q + 8 * m; a0 = max(aF, m) + m; AC = A + 1
    L8 = [a0 + (AC - a0) * k // 8 for k in range(9)]
    ring = np.zeros((m, D), dtype=bool); ar = np.arange(D)
    T = {}; E0 = {}; cache = {}; Mb = 0; Pn = n; Acut = AC; why = "A"
    Mb_end = [None] * 8; ser = []; fail = None
    for a, r in sweep(S, n, A, D):
        # tail of row a (corner.tails)
        ups = [(a - s, s) for s in S if a >= s]
        lo = max([m] + [E0[b] - s for b, s in ups]); L = lcm(n, *[T[b][0] for b, s in ups]); ok = False
        for k in range(1, 25):
            pi = L * k
            if lo + pi + m > D: break
            eq = r[lo:D - pi] == r[lo + pi:D]
            if len(eq) < m: break
            cs = np.concatenate([[0], np.cumsum(eq, dtype=np.int32)]); z = np.flatnonzero(cs[m:] - cs[:-m] == m)
            if len(z):
                z = lo + int(z[0]); x = np.zeros(pi, np.uint8); x[np.arange(z, z + pi) % pi] = r[z:z + pi]
                key = (pi, x.tobytes()); t = cache.get(key)
                if t is None:
                    t = norm(x)
                    if len(cache) < 20000: cache[key] = t
                T[a] = t; E0[a] = z; ok = True; break
        if not ok: Acut = a; why = "no_cert"; break
        T.pop(a - m - 1, None); E0.pop(a - m - 1, None)
        z = E0[a]; pi, bb = T[a]
        if z == 0: mu = 0
        else:
            xp = np.frombuffer(bb, dtype=np.uint8).astype(bool); neq = np.flatnonzero(r[:z] != xp[ar[:z] % pi])
            mu = int(neq[-1]) + 1 if len(neq) else 0
        ring[a % m] = r
        if a >= aF:
            Mb = max(Mb, mu)
            Pn = lcm(Pn, pi)
            if Mb + 2 * qmax + 200 >= D: Acut = a; why = "D"; break
        for k in range(1, 9):
            if a == L8[k] - 1: Mb_end[k - 1] = int(Mb)
        if a >= a0 and (a - a0) % step == 0:
            W = min(Mb + 60, D - Q)
            pos = np.flatnonzero((ring[:, :W] ^ ring[:, Q:W + Q]).any(axis=0))
            dl = len(pos); nc = w0 = w1 = 0
            if dl:
                br = np.flatnonzero(np.diff(pos) > Lam)
                s0 = np.concatenate([[0], br + 1]); e0 = np.concatenate([br, [dl - 1]]); wd = pos[e0] - pos[s0] + 1
                nc = len(wd); w0 = int(wd[0]); w1 = int(wd[1:].max()) if nc > 1 else 0
            ser.append((a, dl, nc, w0, w1, int(Mb)))
    ser = np.array(ser, dtype=np.int64).reshape(-1, 6)
    eighths = []
    for k in range(8):
        sel = ser[(ser[:, 0] >= L8[k]) & (ser[:, 0] < L8[k + 1])]
        if len(sel) == 0: eighths.append(None); continue
        f = lambda c, fn: round(float(fn(sel[:, c])), 2)
        eighths.append(dict(rows=[int(sel[0, 0]), int(sel[-1, 0])], n=len(sel), dmax=f(1, np.max), dmin=f(1, np.min), dmean=f(1, np.mean),
                            cmax=f(2, np.max), cmin=f(2, np.min), cmean=f(2, np.mean), core_w_max=f(3, np.max), later_w_max=f(4, np.max)))
    first = {}
    if len(ser):
        for v in range(1, int(ser[:, 2].max()) + 1): first[v] = int(ser[np.argmax(ser[:, 2] >= v), 0])
    if series_path: np.savez_compressed(series_path, ser=ser.astype(np.int32))
    return dict(i=i, S1=S, n=n, m=m, A=A, D=D, Q=Q, Lam=Lam, P=P, P_check=int(Pn), Q_mult_P=bool(Q % P == 0), aF=aF, a0=a0, step=step,
                Acut=int(Acut), stop=why, n_rows=len(ser), eighths=eighths, Mbar_at_eighth_ends=Mb_end, cluster_first_row=first,
                delta_max_all=int(ser[:, 1].max()) if len(ser) else None, cpu=round(time.process_time() - t0, 1),
                rss_mb=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 2**20)

if __name__ == "__main__":
    a = [x for x in sys.argv[1:] if not x.startswith("--")]; opt = {}
    av = sys.argv[1:]
    for j, x in enumerate(av):
        if x.startswith("--"): opt[x[2:]] = av[j + 1]
    pos = [x for j, x in enumerate(av) if not x.startswith("--") and not (j > 0 and av[j - 1].startswith("--"))]
    i, A, Q = int(pos[0]), int(pos[1]), int(pos[2])
    D = int(pos[3]) if len(pos) > 3 and pos[3] != "auto" else None; step = int(pos[4]) if len(pos) > 4 else 97
    out = opt.get("out", os.path.join(H, "out_scan.jsonl")); qmax = int(opt["qmax"]) if "qmax" in opt else None
    os.makedirs(os.path.join(H, "series"), exist_ok=True)
    sp = os.path.join(H, "series", "w%d_Q%d_A%d_s%d.npz" % (i, Q, A, step))
    o = scan(i, A, Q, D, step, qmax=qmax, series_path=sp)
    with open(out, "a") as f: f.write(json.dumps(o) + "\n")
    print(json.dumps(o))
