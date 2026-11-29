#!/usr/bin/env python3
"""T272 task 3: raw round detection on every census sqrt wall (no fitted laws used), looking for non-affine rounds.
Run from repo root: nice .venv/bin/python -I m11/t272_affine/rounds272.py [thr_mult]
Records of M = running max of pre are cut into bursts at gaps > thr = thr_mult * max(S1) (default 4).
For the burst starts st_k: L_k = st_{k+1} - st_k, second differences D_k = L_{k+1} - L_k over the last half of the rounds,
also split by k mod Q for Q = 1..12 (smallest Q making every residue class constant is reported).
Wobble: W(a) = M(a) - B sqrt(2a/lam) on a in [N/4, N) with census (lam, B); bounded iff R2-type behaviour; we report range
on [N/4, N/2) and [N/2, N) (equal widths = no growth)."""
import json, re, sys, numpy as np
from fractions import Fraction as Fr
mult = int(sys.argv[1]) if len(sys.argv) > 1 else 4
walls = []
for l in open('m5d/results/census.jsonl'):
    r = json.loads(l); f = r.get('fit') or {}
    if f.get('kind') != 'sqrt': continue
    S = [int(x) for x in re.match(r's([0-9-]+)_', r['name']).group(1).split('-')]
    c = f['classes'][0]
    A = Fr(re.match(r'\s*([0-9./]+)k\^2', c['t_k']).group(1)); B = int(re.search(r'\+\s*([0-9]+)k', c['w_k']).group(1))
    walls.append((r['name'], 'm5d/out/s2b/' + r['name'] + '.pre', S, f['q'], 2 * A, B))
for l in open('m5a/walls_exact.jsonl'):
    j = json.loads(l); c = j['classes'][0]
    walls.append((j['tag'].split(':')[-1], j['files']['pre'], j['S1'], j['q'], 2 * Fr(c['t_k']['a2']), int(c['w_k']['a1'])))
print('| wall | q | rounds | D_k (last half) | Q | D per class mod Q | mean D | lam/q^2? | dM per round (last half) | W range [N/4,N/2) | W range [N/2,N) |')
print('|' + '---|' * 11)
bad = []
for nm, pf, S, q, lam, B in walls:
    pre = np.fromfile(pf, dtype=np.int32).astype(np.int64); N = len(pre); M = np.maximum.accumulate(pre)
    rec = np.flatnonzero(np.diff(M, prepend=-1) > 0); gaps = np.diff(rec)
    cut = np.flatnonzero(gaps > mult * max(S)) + 1
    st = np.array([rec[b[0]] for b in np.split(np.arange(len(rec)), cut)])
    Mend = np.array([M[rec[b[-1]]] for b in np.split(np.arange(len(rec)), cut)])
    L = np.diff(st); D = np.diff(L); h0 = len(D) // 2; Dl = D[h0:]
    dM = np.diff(Mend)[h0:]
    Qf = None
    for Q in range(1, 13):
        cls = [sorted(set(Dl[r::Q].tolist())) for r in range(Q)]
        if all(len(c) == 1 for c in cls):
            Qf = Q; break
    a = np.arange(N); W = M - float(B) * np.sqrt(2 * a / float(lam))
    w1 = W[N // 4:N // 2]; w2 = W[N // 2:]
    meanD = Fr(int(Dl.sum()), len(Dl)) if len(Dl) else None
    dms = sorted(set(dM.tolist()))
    print('| %s | %d | %d | %s | %s | %s | %s | %s | %s | %.1f..%.1f (%.1f) | %.1f..%.1f (%.1f) |' % (
        nm[:34], q, len(st), sorted(set(Dl.tolist()))[:6], Qf,
        [Dl[r::Qf][0] for r in range(Qf)] if Qf else '-', meanD, lam / (Qf * Qf) if Qf else '-',
        dms[:6] if len(dms) <= 6 else str(dms[:4]) + '..(%d)' % len(dms),
        w1.min(), w1.max(), w1.max() - w1.min(), w2.min(), w2.max(), w2.max() - w2.min()))
    if Qf is None: bad.append(nm)
print('no periodic second-difference pattern (Q <= 12) at thr_mult=%d:' % mult, bad)
