#!/usr/bin/env python3
"""census.py : T296. Census of stationary defects behind the edge. Reuses m11/t292_nfscan/scan.py's streaming sweep and its
cluster definition (positions d < W where some strip row has x(d) != x(d+Q), grouped at spacing Lam = 2Q + 8m, W = Mbar + 60),
but writes EVERY cluster's column interval at each sampled row, then tracks clusters across samples by overlap, estimates drift
velocities and classifies them (core / edge / moving / stationary).  Two modes (run from the repo root):
  run:      nice .venv/bin/python -I m11/t296_census/census.py run i A Q [--D N] [--step 97] [--wfull] [--out FILE]
                [--insert FILE@MID ...] [--A0 36000] [--dump r0,nr,c0,c1,FILE]
            --insert FILE@MID : positive control, a T294 hit file (m11/t294_sat/hits/..) is inserted into the real table at row A0
            (as t294_sat/realembed.py: window of the widest P-run, columns shifted by a multiple of Q, rows A0-m+1..A0 overwritten by
            the hit, later rows follow the TRUE rule; MID is the target centre column; i must be 2).  --wfull: scan up to D-Q instead of
            Mbar+60 (needed when a hit lies beyond the edge).  --dump: also save rows r0..r0+nr-1, columns c0..c1-1 (one file, bits).
  analyze:  nice .venv/bin/python -I m11/t296_census/census.py analyze FILE [FILE ...]   (tracks, classes, JSON summary to stdout)"""
import sys, os, json, time
import numpy as np
H = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(H, "..", "t292_nfscan")); sys.path.insert(0, os.path.join(H, "..", "t37_product"))
import scan as SC
prod = SC.prod; lcm = SC.lcm; norm = SC.norm

def sweep(S, n, A, D, ov=None):
    """scan.sweep with an optional override ov: {t: [(a, val)]} applied to cell (a, d = t-2a) right after it is computed"""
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
            if ov and t in ov:
                for a, v in ov[t]: cur[m + a] = bool(v)
            rlo = max(0, (t - D + 2) // 2); rhi = min(A, t // 2)
            if rlo <= rhi:
                xs = a_all[rlo:rhi + 1]; buf[xs % NB, t - 2 * xs] = cur[m + rlo:m + rhi + 1]
        if (t - D + 1) % 2 == 0 and 0 <= (t - D + 1) // 2 <= A:
            a = (t - D + 1) // 2; yield a, buf[a % NB]

T293 = os.path.join(H, "..", "t293_SH"); HITS = os.path.join(H, "..", "t294_sat", "hits")
Q2, m2 = 154, 12
MIN_ROWS = 2000     # a stationary cluster must keep both ends inside a band of width DELTA for at least this many rows
GAPS = (24,)   # fine grouping gap (2m): "segments"; the Lam-clusters are the scan.py definition

def build_override(specs, A0, D):
    """specs: ['hitfile@mid', ...] (wall 2). Returns ov dict for sweep and a list of dicts describing the insertions."""
    S, n = prod.C.ff.walls()[2][:2]; S = sorted(S); m = S[-1]
    need = {}
    for sp in specs:
        f, mid = sp.split("@"); lines = open(os.path.join(HITS, f)).read().split("\n"); hd = lines[0].split()
        need[sp] = (f, int(mid), hd[2], int(hd[4]), int(hd[6]), int(hd[8]), int(hd[10]), [l for l in lines[1:] if l])
    pats = {}
    for v in need.values():
        nm = v[2]
        if nm not in pats: pats[nm] = (np.load(os.path.join(T293, "pat_w2_%s.npy" % nm)).astype(np.int8), int(open(os.path.join(T293, "pat_w2_%s.a0" % nm)).read()))
    rows = {}
    for a, r in sweep(S, n, A0, D):
        if a > A0 - m: rows[a] = r.copy()
        if a == A0: break
    ov = {}; info = []
    for sp, (f, mid, nm, w, p, t, b, hr) in need.items():
        pat, a0 = pats[nm]; tau = len(pat); Wd = len(hr[0]); col0 = 3000 + b - 2 * m
        ok = np.ones(D, bool)
        for a in range(A0 - m + 1, A0 + 1): ok &= (rows[a] == pat[(a - a0) % tau][np.arange(D) % Q2].astype(bool))
        c0 = col0 + Q2 * round((mid - Wd // 2 - col0) / Q2)
        inrun = bool(ok[c0:c0 + Wd].all()) if 0 <= c0 and c0 + Wd <= D else False
        hit = np.array([[int(c) for c in r] for r in hr], dtype=np.uint8)
        nd = 0
        for a in range(A0 - m + 1, A0 + 1):
            r = (a - a0 - t) % p
            for j in range(Wd):
                d = c0 + j; ov.setdefault(2 * a + d, []).append((a, hit[r, j]))
                nd += int(hit[r, j] != rows[a][d])
        info.append(dict(file=f, phase=nm, w=w, p=p, c0=c0, Wd=Wd, window_in_P_run=inrun, cells_changed_in_rows=nd))
    return ov, info

def colperiod(ring, x0, x1, divs, D):
    """smallest divisor c of Q, c <= (x1-x0)/2, with x(d) = x(d+c) on [x0, x1) in all strip rows (ring), else 0: the segment plus its 2m
    margins is then a piece of ONE column-periodic phase (no defect against its margins); 0 = not column-periodic at any such c."""
    x0 = max(0, x0); x1 = min(D, x1); B = ring[:, x0:x1]; wb = x1 - x0
    for c in divs:
        if c > wb // 2: break
        if (B[:, c:] == B[:, :-c]).all(): return c
    return 0

def census(i, A, Q, D=None, step=97, wfull=False, insert=None, A0=36000, dump=None, out=None):
    t0 = time.process_time()
    S, n = prod.C.ff.walls()[i][:2]; S = sorted(S); m = S[-1]
    ref = [json.loads(l) for l in open(os.path.join(H, "..", "t100_nf", "out_nf_walls.jsonl"))]
    ref = [o for o in ref if o["i"] == i][-1]
    aF = ref["aF"]; P = ref["P"]
    if D is None: D = int(1.2 * ref["Mb"] * (A / ref["A"]) ** 0.5 + 2 * Q + 400)
    qmax = Q; Lam = 2 * Q + 8 * m; a0 = max(aF, m) + m
    ov = None; info = []
    if insert: ov, info = build_override(insert, A0, D)
    ring = np.zeros((m, D), dtype=bool); ar = np.arange(D); divs = [c for c in range(1, Q + 1) if Q % c == 0]; cnt = np.zeros(D, dtype=np.int32); NP = -(-MIN_ROWS // step) + 1
    T = {}; E0 = {}; cache = {}; Mb = 0; Pn = n; Acut = A + 1; why = "A"; nsamp = 0; dumped = []
    f = open(out, "w") if out else None
    for a, r in sweep(S, n, A, D, ov):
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
                key = (pi, x.tobytes()); tt = cache.get(key)
                if tt is None:
                    tt = norm(x)
                    if len(cache) < 20000: cache[key] = tt
                T[a] = tt; E0[a] = z; ok = True; break
        if not ok: Acut = a; why = "no_cert"; break
        T.pop(a - m - 1, None); E0.pop(a - m - 1, None)
        z = E0[a]; pi, bb = T[a]
        if z == 0: mu = 0
        else:
            xp = np.frombuffer(bb, dtype=np.uint8).astype(bool); neq = np.flatnonzero(r[:z] != xp[ar[:z] % pi])
            mu = int(neq[-1]) + 1 if len(neq) else 0
        ring[a % m] = r
        if a >= aF:
            Mb = max(Mb, mu); Pn = lcm(Pn, pi)
            if not wfull and Mb + 2 * qmax + 200 >= D: Acut = a; why = "D"; break
        if dump and dump[0] <= a < dump[0] + dump[1]: dumped.append(r[dump[2]:dump[3]].copy())
        if a >= a0 and (a - a0) % step == 0:
            W = D - Q if wfull else min(Mb + 60, D - Q)
            pos = np.flatnonzero((ring[:, :W] ^ ring[:, Q:W + Q]).any(axis=0)); dl = len(pos); cl = []; sg = {}
            if dl:
                br = np.flatnonzero(np.diff(pos) > Lam)
                s0 = np.concatenate([[0], br + 1]); e0 = np.concatenate([br, [dl - 1]])
                cl = [[int(pos[s]), int(pos[e]), int(e - s + 1)] for s, e in zip(s0, e0)]
                for g in GAPS:
                    br = np.flatnonzero(np.diff(pos) > g); s1 = np.concatenate([[0], br + 1]); e1 = np.concatenate([br, [dl - 1]])
                    sg[g] = [[int(pos[s]), int(pos[e]), int(e - s + 1), colperiod(ring, int(pos[s]) - 2 * m, int(pos[e]) + 2 * m + 1, divs, D)]
                             for s, e in zip(s1, e1)]
            nsamp += 1
            # cell-level persistence (independent of tracking): columns flagged at >= NP consecutive samples (>= MIN_ROWS rows), grouped at gap 24
            fl = np.zeros(D, dtype=bool); fl[pos] = True; cnt = np.where(fl, cnt + 1, 0)
            pp = np.flatnonzero(cnt >= NP); pers = []
            if len(pp):
                br = np.flatnonzero(np.diff(pp) > 24); s1 = np.concatenate([[0], br + 1]); e1 = np.concatenate([br, [len(pp) - 1]])
                pers = [[int(pp[x]), int(pp[y])] for x, y in zip(s1, e1)]
            if f: f.write(json.dumps(dict(a=a, Mb=int(Mb), mu=mu, dl=dl, cl=cl, sg=sg, pers=pers)) + "\n")
    meta = dict(meta=True, i=i, S1=S, n=n, m=m, A=A, D=D, Q=Q, Lam=Lam, P=P, P_check=int(Pn), Q_mult_P=bool(Q % P == 0), aF=aF, a0=a0,
                step=step, wfull=wfull, Acut=int(Acut), stop=why, n_samples=nsamp, insert=info, A0=A0 if insert else None,
                cpu=round(time.process_time() - t0, 1))
    if dump and dumped: np.savez_compressed(out.replace(".jsonl", "_dump.npz"), rows=np.packbits(np.array(dumped, dtype=bool), axis=1), r0=dump[0], c0=dump[2], c1=dump[3])
    if f: f.write(json.dumps(meta) + "\n"); f.close()
    return meta

if __name__ == "__main__":
    av = sys.argv[1:]
    if av[0] == "run":
        opt = {}; ins = []; pos = []; j = 1
        while j < len(av):
            x = av[j]
            if x == "--wfull": opt["wfull"] = True; j += 1
            elif x == "--insert": ins.append(av[j + 1]); j += 2
            elif x.startswith("--"): opt[x[2:]] = av[j + 1]; j += 2
            else: pos.append(x); j += 1
        i, A, Q = int(pos[0]), int(pos[1]), int(pos[2])
        dump = None
        if "dump" in opt: q = opt["dump"].split(","); dump = (int(q[0]), int(q[1]), int(q[2]), int(q[3]))
        out = opt.get("out", os.path.join(H, "data", "w%d_Q%d_A%d.jsonl" % (i, Q, A)))
        print(json.dumps(census(i, A, Q, int(opt["D"]) if "D" in opt else None, int(opt.get("step", 97)), opt.get("wfull", False),
                                ins or None, int(opt.get("A0", 36000)), dump, out)))


# ---------------------------------------------------------------- analysis (tracking, velocities, classes)
DELTA = 12          # = m (columns): max range of each end over the window; v <= DELTA / MIN_ROWS = 0.006 col/row
VMAX = 1.0          # col/row: cap for stage-2 linking (leftward spread is at most 1 col/row, T291 Lemma 2)
EDGE_TOL = 20       # at the edge if the right end is within EDGE_TOL of Mbar - 1 (flagged d < Mbar; observed Mbar-1-hi <= 16 on all 31 walls)

def load(path):
    L = [json.loads(l) for l in open(path)]
    return L[:-1], L[-1]

def track(samples, key):
    """link intervals of consecutive samples by overlap (greedy, largest overlap first, one-to-one). Returns a list of tracks,
    each a list of (a, lo, hi, Mb)."""
    tracks = []; prev = []; prev_a = 0          # prev: list of (lo, hi, track index)
    for o in samples:
        cur = o["cl"] if key == "cl" else o["sg"]["24"]
        pairs = []
        for j, (lo, hi, *_r) in enumerate(cur):
            for k, (plo, phi, ti) in enumerate(prev):
                ov = min(hi, phi) - max(lo, plo) + 1
                if ov > 0: pairs.append((ov, j, k))
        pairs.sort(reverse=True); usedj = set(); usedk = set(); assign = {}
        for ov, j, k in pairs:
            if j in usedj or k in usedk: continue
            usedj.add(j); usedk.add(k); assign[j] = prev[k][2]
        # stage 2: a thin zone moving up to VMAX col/row can jump past its own width between samples (front width ~70 at 0.8 col/row
        # x 97 rows); link leftovers by centre distance <= VMAX * (row gap) and similar width
        left_j = [j for j in range(len(cur)) if j not in usedj]; left_k = [k for k in range(len(prev)) if k not in usedk]
        if left_j and left_k:
            gap = o["a"] - prev_a; c2 = []
            for j in left_j:
                lo, hi = cur[j][:2]
                for k in left_k:
                    plo, phi, ti = prev[k]; dc = abs((lo + hi) / 2 - (plo + phi) / 2)
                    if dc <= VMAX * gap and 0.67 <= (hi - lo + 1) / (phi - plo + 1) <= 1.5: c2.append((dc, j, k))
            c2.sort()
            for dc, j, k in c2:
                if j in usedj or k in usedk: continue
                usedj.add(j); usedk.add(k); assign[j] = prev[k][2]
        prev_a = o["a"]
        new = []
        for j, (lo, hi, *_r) in enumerate(cur):
            if j in assign: ti = assign[j]
            else: ti = len(tracks); tracks.append([])
            tracks[ti].append((o["a"], lo, hi, o["Mb"], cur[j][3] if len(cur[j]) > 3 else -1)); new.append((lo, hi, ti))
        prev = new
    return tracks

def longest_still(tr, delta=DELTA):
    """longest run of consecutive samples where max-min of lo and of hi are both <= delta (two pointers, monotone deques)"""
    from collections import deque
    n = len(tr); best = (0, 0, 0); i = 0
    dq = [deque(), deque(), deque(), deque()]      # maxlo, minlo, maxhi, minhi
    lo = [t[1] for t in tr]; hi = [t[2] for t in tr]
    for j in range(n):
        for dd, arr, ismax in ((dq[0], lo, 1), (dq[1], lo, 0), (dq[2], hi, 1), (dq[3], hi, 0)):
            while dd and ((arr[dd[-1]] <= arr[j]) if ismax else (arr[dd[-1]] >= arr[j])): dd.pop()
            dd.append(j)
        while lo[dq[0][0]] - lo[dq[1][0]] > delta or hi[dq[2][0]] - hi[dq[3][0]] > delta:
            i += 1
            for dd in dq:
                while dd and dd[0] < i: dd.popleft()
        d = tr[j][0] - tr[i][0]
        if d > best[0]: best = (d, i, j)
    return best

def slope(x, y):
    if len(x) < 3 or x[-1] == x[0]: return 0.0
    return float(np.polyfit(np.array(x, float), np.array(y, float), 1)[0])

def classify(tr, m, min_rows=MIN_ROWS, delta=DELTA):
    a = [t[0] for t in tr]; lo = [t[1] for t in tr]; hi = [t[2] for t in tr]; Mb = [t[3] for t in tr]
    K = 2 * m; n = len(tr)
    d = dict(first=a[0], last=a[-1], life=a[-1] - a[0], n=n, lo0=lo[0], hi0=hi[0], lo1=lo[-1], hi1=hi[-1], width0=hi[0] - lo[0] + 1,
             wmax=max(h - l + 1 for l, h in zip(lo, hi)), v_lo=round(slope(a, lo), 4), v_hi=round(slope(a, hi), 4))
    # still run: only samples that are neither at the core (lo < K) nor pinned to the edge (|hi - (Mbar - 1)| <= EDGE_TOL) count;
    # a front sitting at the edge zone for 2000 rows before it leaves is the edge zone, not a stationary defect
    free = [l >= K and abs(h - (mb - 1)) > EDGE_TOL for l, h, mb in zip(lo, hi, Mb)]
    dur = 0; i = j = 0; k = 0
    while k < n:
        if not free[k]: k += 1; continue
        e = k
        while e + 1 < n and free[e + 1]: e += 1
        dd, ii, jj = longest_still(tr[k:e + 1], delta)
        if dd > dur: dur, i, j = dd, k + ii, k + jj
        k = e + 1
    d["still_rows"] = dur; d["still_from"] = a[i]; d["still_to"] = a[j]
    cp = [t[4] for t in tr[i:j + 1]]; d["cp_frac"] = round(sum(c > 0 for c in cp) / len(cp), 3) if cp and cp[0] >= 0 else None
    d["cp_mode"] = max(set(cp), key=cp.count) if cp else None
    if sum(l < K for l in lo) * 2 > n: d["cls"] = "core"
    elif sum(abs(h - (mb - 1)) <= EDGE_TOL for h, mb in zip(hi, Mb)) * 2 > n: d["cls"] = "edge"
    elif dur >= min_rows: d["cls"] = "stationary"
    elif n == 1: d["cls"] = "transient"      # seen at one sample only (fast outward movers, ~5 col/row, jump past their width)
    elif d["life"] < min_rows and max(lo) - min(lo) <= delta and max(hi) - min(hi) <= delta: d["cls"] = "short"
    else: d["cls"] = "moving"
    return d

def summarize(path, min_rows=MIN_ROWS, delta=DELTA, first_row=0, last_row=10**12):
    samples, meta = load(path); samples = [o for o in samples if first_row <= o["a"] <= last_row]
    out = dict(file=os.path.basename(path), i=meta["i"], Q=meta["Q"], A=meta["A"], D=meta["D"], stop=meta["stop"], Acut=meta["Acut"], n_samples=len(samples),
               Mb_end=samples[-1]["Mb"] if samples else None)
    if samples and "pers" in samples[0]:
        K = 2 * meta["m"]; fr = []
        for o in samples:
            ex = [(sl, sh) for sl, sh, *_r in o["sg"]["24"] if sl < K or abs(sh - (o["Mb"] - 1)) <= EDGE_TOL]   # segments at the core or at the edge
            fr.append(dict(a=o["a"], Mb=o["Mb"], cl=[[lo, hi, 0] for lo, hi in o["pers"] if not any(lo <= sh and hi >= sl for sl, sh in ex)]))
        pt = track(fr, "cl")
        out["persistent_free"] = [dict(first=t[0][0], last=t[-1][0], lo0=t[0][1], hi0=t[0][2], lo1=t[-1][1], hi1=t[-1][2], n=len(t)) for t in pt]
    for key, nm in (("cl", "clusters"), ("sg", "segments")):
        tr = [classify(t, meta["m"], min_rows, delta) for t in track(samples, key)]
        cnt = {}
        for t in tr: cnt[t["cls"]] = cnt.get(t["cls"], 0) + 1
        oth = [t for t in tr if t["cls"] not in ("core", "edge")]; nm_ = max(oth, key=lambda t: t["still_rows"]) if oth else None
        out[nm] = dict(stationary_defectlike=sum(1 for t in tr if t["cls"] == "stationary" and (t["cp_frac"] is None or t["cp_frac"] < 0.5)),
                       max_still_other=(nm_["still_rows"] if nm_ else 0), max_still_track=({x: nm_[x] for x in ("first", "lo0", "hi0", "cls", "life")} if nm_ else None), n_tracks=len(tr), counts=cnt, stationary=[t for t in tr if t["cls"] == "stationary"],
                       moving_speeds=sorted(set(round(abs(t["v_hi"]), 3) for t in tr if t["cls"] == "moving" and t["n"] >= 5))[-3:],
                       edge_wmax=max([t["wmax"] for t in tr if t["cls"] == "edge"] or [0]))
    return out

if __name__ == "__main__" and av[0] == "analyze":
    opt = {}; files = []; j = 1
    while j < len(av):
        if av[j].startswith("--"): opt[av[j][2:]] = av[j + 1]; j += 2
        else: files.append(av[j]); j += 1
    for f in files:
        print(json.dumps(summarize(f, int(opt.get("min_rows", MIN_ROWS)), int(opt.get("delta", DELTA)), int(opt.get("first_row", 0)), int(opt.get("last_row", 10**12)))))


def periodic_check(npz, lo, hi, m, Q, pmax=400):
    """npz: dump written by run --dump (consecutive rows r0.., columns c0..c1-1). For a stationary cluster with flagged interval [lo, hi]:
    minimal time period p of the cells [lo-2m, hi+2m] (needs rows >= 2p), minimal column period c <= width/2 of the same block (c exists: the cluster is a piece of one column-periodic phase, no defect against its margins), whether both margins [lo-2m, lo) and (hi, hi+2m] are Q-periodic
    in every dumped row (x(d) = x(d+Q): phase P on the margins), and the minimal time period of each margin."""
    z = np.load(npz); c0 = int(z["c0"]); c1 = int(z["c1"]); R = np.unpackbits(z["rows"], axis=1)[:, :c1 - c0].astype(bool); nr = len(R)
    def per(X):
        for p in range(1, min(pmax, nr // 2) + 1):
            if (X[p:] == X[:-p]).all(): return p
        return None
    sl = lambda a, b: slice(a - c0, b - c0)
    band = R[:, sl(lo - 2 * m, hi + 2 * m + 1)]
    lm = R[:, sl(lo - 2 * m, lo)]; rm = R[:, sl(hi + 1, hi + 2 * m + 1)]
    lq = (lm == R[:, sl(lo - 2 * m + Q, lo + Q)]).all(); rq = (rm == R[:, sl(hi + 1 + Q, hi + 2 * m + 1 + Q)]).all()
    wb = band.shape[1]; cper = None
    for c in range(1, wb // 2 + 1):          # spatial period of the whole band incl. margins (None: not column-periodic at any c <= width/2)
        if (band[:, c:] == band[:, :-c]).all(): cper = c; break
    return dict(rows=nr, band_col_period=cper, period_band=per(band), margins_Q_periodic=bool(lq and rq), left_Q=bool(lq), right_Q=bool(rq), period_left=per(lm), period_right=per(rm))

if __name__ == "__main__" and av[0] == "period":
    # period NPZ lo hi m Q
    print(json.dumps(periodic_check(av[1], int(av[2]), int(av[3]), int(av[4]), int(av[5]))))
