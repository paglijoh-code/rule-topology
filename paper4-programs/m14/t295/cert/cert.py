import re, sys, time, hashlib, io
import numpy as np
S = (1, 2, 4, 7, 9, 10, 12)
M, N, PER = 12, 7, 154
PH = 11
OUT = io.StringIO()
def pr(*a):
    print(*a); print(*a, file=OUT)

HP = {'R': 'hit_R_w27_p11_t0_b2.txt', 'L': 'hit_L_w32_p11_t0_b5.txt', 'F': 'hit_F_w55_p11_t0_b8.txt'}
files = []
pats, a0s, defs = {}, {}, {}
for P in 'RLF':
    f = f'm11/t293_SH/pat_w2_{P}.npy'; g = f'm11/t293_SH/pat_w2_{P}.a0'
    pats[P] = np.load(f).astype(np.int64); a0s[P] = int(open(g).read().split()[0])
    assert pats[P].shape == (11, 154)
    files += [f, g]
    h = 'm11/t294_sat/hits/' + HP[P]; files.append(h)
    lines = open(h).read().split('\n')
    hd = lines[0]
    ph = re.search(r'phase (\w) w (\d+) p (\d+) t (\d+) b (\d+)', hd)
    c0 = int(re.search(r'column of char 0 = (\d+)', hd).group(1))
    a0h = int(re.search(r'a0=(\d+)', hd).group(1))
    assert ph.group(1) == P and a0h == a0s[P]
    w, p, t, b = (int(ph.group(i)) for i in (2, 3, 4, 5))
    rows = [l.strip() for l in lines[1:] if l.strip()]
    assert len(rows) == p and len({len(r) for r in rows}) == 1
    H = np.array([[int(ch) for ch in r] for r in rows], dtype=np.int64)
    assert H.shape[1] == w + 4 * M
    defs[P] = dict(w=w, p=p, t=t, b=b, c0=c0, H=H, Wd=H.shape[1], a0=a0s[P])

def Pcell(P, a, d): return int(pats[P][(a - a0s[P]) % 11][d % PER])
def Prow(P, a, dlo, dhi):
    return pats[P][(a - a0s[P]) % 11][np.arange(dlo, dhi) % PER]
def Xcell(P, a, d):
    D = defs[P]; j = d - D['c0']
    if 0 <= j < D['Wd']: return int(D['H'][(a - D['a0'] - D['t']) % D['p']][j])
    return Pcell(P, a, d)
def Xrow(P, a, dlo, dhi):
    r = Prow(P, a, dlo, dhi).copy(); D = defs[P]
    for d in range(max(dlo, D['c0']), min(dhi, D['c0'] + D['Wd'])):
        r[d - dlo] = D['H'][(a - D['a0'] - D['t']) % D['p']][d - D['c0']]
    return r

def rule_cell(f, a, d):
    v = 1 if d % N != 0 else 0
    for s in S:
        v *= 1 - f(a - s, d + s)
        v *= 1 - f(a, d - s)
    return v

def rule_vec(G, r0, c0_, rows, cols):
    """G: 2D array with G[i,j]=x(r0+i, c0_+j). Return violation mask for rows a in [r0+12, r0+12+rows), d in [c0_+12, c0_+12+cols)."""
    ds = np.arange(c0_ + 12, c0_ + 12 + cols)
    res = np.zeros((rows, cols), dtype=bool)
    for i in range(rows):
        ii = i + 12
        v = (ds % N != 0).astype(np.int64)
        for s in S:
            v = v * (1 - G[ii - s, 12 + s:12 + s + cols]) * (1 - G[ii, 12 - s:12 - s + cols])
        res[i] = v != G[ii, 12:12 + cols]
    return res

results = {}
def report(name, ok, detail):
    results[name] = ok
    pr(f'{name}: {"PASS" if ok else "FAIL"} -- {detail}')

def divisors(n): return [k for k in range(1, n + 1) if n % k == 0]

# ---- check 1
ok = True; det = []
for P in 'RLF':
    viol = sum(rule_cell(lambda a, d: Pcell(P, a, d), a, d) != Pcell(P, a, d)
               for a in range(a0s[P], a0s[P] + 11) for d in range(PER))
    pat = pats[P]
    dper = min(k for k in divisors(154) if all((np.roll(pat, -k, axis=1) == pat).all() for _ in [0]))
    aper = min(k for k in divisors(11) if (np.roll(pat, -k, axis=0) == pat).all())
    det.append(f'{P}: violations {viol}, least d-period {dper}, least a-period {aper}')
    ok &= viol == 0
    defs[P]['dper'] = dper
report('CHECK1 P global solution', ok, '; '.join(det))

# ---- check 2
ok = True; det = []
for P in 'RLF':
    D = defs[P]; bad = 0
    for r in range(D['p']):
        a = D['a0'] + D['t'] + r
        pr_ = Prow(P, a, D['c0'], D['c0'] + D['Wd'])
        for j in list(range(2 * M)) + list(range(D['Wd'] - 2 * M, D['Wd'])):
            bad += int(D['H'][r][j] != pr_[j])
    det.append(f'{P}: margin mismatches {bad} of {D["p"] * 4 * M}')
    ok &= bad == 0
report('CHECK2 margins', ok, '; '.join(det))

# ---- check 3
ok = True; det = []
for P in 'RLF':
    D = defs[P]; cnt = 0; rowdiff = []; cols = []
    for r in range(D['p']):
        a = D['a0'] + D['t'] + r
        lo = D['c0'] + 2 * M
        x = Xrow(P, a, lo, lo + D['w']); pp = Prow(P, a, lo, lo + D['w'])
        dif = np.nonzero(x != pp)[0]
        cnt += len(dif); rowdiff.append(int(len(dif) > 0))
        cols += [lo + int(k) for k in dif]
    det.append(f'{P}: band cols {D["c0"]+2*M}..{D["c0"]+2*M+D["w"]-1}, differing cells {cnt} of {D["p"]*D["w"]}, rows differing {rowdiff}, leftmost {min(cols) if cols else None}, rightmost {max(cols) if cols else None}')
    ok &= cnt > 0
report('CHECK3 band differs', ok, '; '.join(det))

# ---- check 4
ok = True; det = []
for P in 'RLF':
    D = defs[P]; dlo = D['c0'] - 3 * M; dhi = D['c0'] + D['Wd'] + 3 * M
    f = lambda a, d, P=P: Xcell(P, a, d)
    v1 = sum(rule_cell(f, a, d) != f(a, d) for a in range(D['a0'], D['a0'] + D['p']) for d in range(dlo, dhi))
    r0 = D['a0'] - 12; cs = dlo - 12
    G = np.array([Xrow(P, r0 + i, cs, dhi + 12) for i in range(12 + 11)])
    mask = rule_vec(G, r0, cs, 11, dhi - dlo)
    v2 = int(mask.sum())
    det.append(f'{P}: cols [{dlo},{dhi}) violations loops {v1}, vectorised {v2}')
    ok &= (v1 == 0 and v2 == 0 and v1 == v2)
report('CHECK4 defect global solution', ok, '; '.join(det))

# ---- check 5
def torus_check(P, placements, K, shift_rows=0):
    """placements: list of column offsets (absolute d of block start). Returns violations."""
    D = defs[P]; Lc = PER * K
    T = np.zeros((11, Lc), dtype=np.int64)
    for i in range(11):
        T[i] = Prow(P, D['a0'] + i, 0, Lc)
    for off in placements:
        for i in range(11):
            a = D['a0'] + i
            blk = D['H'][(a - D['a0'] - D['t'] + shift_rows) % D['p']]
            for j in range(D['Wd']):
                T[i][(off + j) % Lc] = blk[j]
    dd = np.arange(Lc)
    viol = 0
    for i in range(11):
        v = (dd % N != 0).astype(np.int64)
        # row-internal dependence: sequential on columns; use cell evaluation for exactness
        for d in range(Lc):
            val = 1 if d % N != 0 else 0
            for s in S:
                val *= (1 - T[(i - s) % 11][(d + s) % Lc]) * (1 - T[i][(d - s) % Lc])
            viol += int(val != T[i][d])
    return viol
ok = True; det = []
K = 7
for P in 'RLF':
    D = defs[P]; c0 = D['c0']; w = D['w']
    ks = (0, 1, 3)
    pl = [c0 + PER * k for k in ks]
    bands = [(p_ + 2 * M, p_ + 2 * M + w - 1) for p_ in pl]
    gaps = [bands[i + 1][0] - bands[i][1] - 1 for i in range(2)] + [bands[0][0] + PER * K - bands[2][1] - 1]
    v = torus_check(P, pl, K)
    box_overlap_possible = D['Wd'] > PER
    det.append(f'{P}: K={K}, k={ks}, band gaps (empty cols, incl. wrap) {gaps}, min {min(gaps)} (>=2m={2*M}; min alignment gap 154-w={PER-w}), violations {v}; overlapping-margin case: {"possible" if box_overlap_possible else "impossible (block width %d < 154, so boxes of copies 154 apart cannot overlap)" % D["Wd"]}')
    ok &= v == 0 and min(gaps) == PER - w and len(set(gaps)) == 3
    # negative controls
    nz = [sh for sh in range(1, PER) if torus_check(P, [c0, c0 + PER + sh], K) == 0] if False else None
report('CHECK5a gluing positive', ok, '; '.join(det))
ok = True; det = []
for P in 'RLF':
    D = defs[P]; c0 = D['c0']
    passing = []; failing = 0
    for sh in range(1, PER):
        v = torus_check(P, [c0, c0 + PER + sh], 3)
        if v == 0: passing.append(sh)
        else: failing += 1
    # row (time) shift negative control
    vt = torus_check(P, [c0, c0 + PER * 2], 3, shift_rows=1)
    det.append(f'{P}: second copy shifted by sh in 1..153 (K=3): {failing} fail, {len(passing)} pass {passing}; d-period of P {D["dper"]}; time-shifted copy by 1 row: violations {vt}; bands closer than 2m: cannot be built with 154-aligned copies (min band gap {PER - D["w"]})')
    ok &= (failing > 0 and vt > 0 and all(sh % D['dper'] == 0 for sh in passing))
report('CHECK5b negative controls (fail expected except shifts that are multiples of P d-period)', ok, '; '.join(det))

# ---- check 6
ok = True; det = []
for P in 'RLF':
    D = defs[P]; lo = D['c0'] - 400; hi = D['c0'] + D['Wd'] + 400; W = hi - lo
    ext_lo, ext_hi = lo - 12, hi + 12
    ds = np.arange(ext_lo, ext_hi)
    rows = {}
    for a in range(D['a0'], D['a0'] + 12):
        rows[a] = Xrow(P, a, ext_lo, ext_hi)
    bad = 0; Nr = 2000
    for a in range(D['a0'] + 12, D['a0'] + 12 + Nr):
        base = Prow(P, a, ext_lo, ext_hi)
        A = np.ones(W, dtype=np.int64)
        for s in S:
            A *= 1 - rows[a - s][12 + s:12 + s + W]
        leg = (ds[12:12 + W] % N != 0)
        new = base.copy()
        for k in range(W):
            if A[k] == 0 or not leg[k]:
                new[12 + k] = 0; continue
            v = 1
            for s in S:
                v *= 1 - new[12 + k - s]
            new[12 + k] = v
        exp = Xrow(P, a, ext_lo, ext_hi)
        bad += int((new[12:12 + W] != exp[12:12 + W]).sum())
        rows[a] = new
        del rows[a - 12]
    det.append(f'{P}: {Nr} rows evolved over {W} columns, mismatches {bad}')
    ok &= bad == 0
report('CHECK6 forward persistence', ok, '; '.join(det))

# ---- check 7
ok = True; det = []
for P in 'RLF':
    D = defs[P]; res = {}; allok = True
    for k in range(1, 45):
        Q = 7 * k
        good = True
        for a_start in range(D['a0'], D['a0'] + 11):
            found = False
            lo = D['c0'] - Q - PER; hi = D['c0'] + D['Wd'] + PER
            for a in range(a_start, a_start + 12):
                if (Xrow(P, a, lo, hi) != Xrow(P, a, lo + Q, hi + Q)).any(): found = True; break
            good &= found
        res[Q] = good; allok &= good
    bad = [q for q, g in res.items() if not g]
    det.append(f'{P}: all 44 Q have a witness in every 12-row block: {allok}; Q lacking: {bad}')
    ok &= allok
report('CHECK7 Q-defects', ok, '; '.join(det))

pr('\nsha256:')
sh = []
for f in files:
    h = hashlib.sha256(open(f, 'rb').read()).hexdigest(); sh.append((f, h)); pr(f'{h}  {f}')
cpu = time.process_time()
pr(f'\nCPU time: {cpu:.1f} s')
pr('ALL PASS' if all(results.values()) else 'SOME FAIL')
cmd = 'nice -n 10 .venv/bin/python -I m14/t295/cert/cert.py'
with open('m14/t295/cert/CERT.md', 'w') as fh:
    fh.write('# T295 certificate (fresh code)\n\nCommand: `' + cmd + '`\n\n```\n' + OUT.getvalue() + '```\n')
