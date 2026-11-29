#!/usr/bin/env python3
"""T272 task 3b: recompute rounds from the raw pre arrays (fit3's clustering, records < GAP rows apart form a round;
T_j = first record row, L_j = M after the round) and test R1 and R2 on every row, for every census sqrt wall.
Run from repo root: nice .venv/bin/python -I m11/t272_affine/verify272.py [GAP=40]
R1 (super-rounds): with q = census class count, super-round k starts at T_{j0+kq}; its length must be affine in k
  (second difference constant = s) for all k to the end of data.
R2: for every row a >= T_{j0}, k(a) = index of the super-round containing a; report min/max of M(a) - Delta*k(a),
  the width, and the width split into first/second half of the rows (growth would show as a larger second half)."""
import json, re, sys, numpy as np
GAP = int(sys.argv[1]) if len(sys.argv) > 1 else 40
def rounds(p):
    M = np.maximum.accumulate(p); idx = np.nonzero(np.diff(M))[0] + 1
    cl = [[idx[0]]]
    for i, g in zip(idx[1:], np.diff(idx)):
        (cl.append([i]) if g > GAP else cl[-1].append(i))
    return np.array([c[0] for c in cl]), np.array([M[c[-1]] for c in cl]), M
walls = []
for l in open('m5d/results/census.jsonl'):
    r = json.loads(l); f = r.get('fit') or {}
    if f.get('kind') == 'sqrt':
        walls.append((r['name'], 'm5d/out/s2b/' + r['name'] + '.pre', f['q'], f['j0'], f['Delta'], f['s']))
for l in open('m5a/walls_exact.jsonl'):
    j = json.loads(l)
    walls.append((j['tag'].split(':')[-1], j['files']['pre'], j['q'], j['j0'], j['Delta'], j['s']))
print('| wall | q | j0 | super-rounds after j0 | R1: 2nd diffs of super-round lengths | s | R2: M - Delta k range | width | width 1st/2nd half | width/Delta |')
print('|' + '---|' * 10)
for nm, pf, q, j0, D, s in walls:
    pre = np.fromfile(pf, dtype=np.int32).astype(np.int64); N = len(pre)
    T, L, M = rounds(pre)
    st = T[j0::q]                      # super-round starts (class 0)
    ln = np.diff(st); d2 = sorted(set(np.diff(ln).tolist()))
    a = np.arange(st[0], N); k = np.searchsorted(st, a, side='right') - 1
    W = M[a] - D * k; half = len(a) // 2
    w1 = W[:half].max() - W[:half].min(); w2 = W[half:].max() - W[half:].min()
    print('| %s | %d | %d | %d | %s | %s | %d..%d | %d | %d / %d | %.2f |' % (nm[:40], q, j0, len(st), d2, s, W.min(), W.max(),
          W.max() - W.min(), w1, w2, (W.max() - W.min()) / D))
