#!/usr/bin/env python3
"""T272 task 1: tabulate lambda (round second difference, rows) and B (edge gain per round) against rule data.
Run from repo root: nice .venv/bin/python -I m11/t272_affine/tab272.py
Sources: m5d/results/census.jsonl (fit.kind == 'sqrt'), m5a/walls_exact.jsonl; tail period p from the census .json summaries.
h = least eventual period of the one-heap P-sequence w of S1 (w(x)=1 iff no s in S1, s<=x, with w(x-s)=1).
n = period of the second-heap pattern g (name field g..., preperiod from _p..)."""
import json, re, os
from fractions import Fraction as Fr
from math import gcd

def heap_period(S, L=20000):
    w = []
    for x in range(L):
        w.append(0 if any(s <= x and w[x - s] for s in S) else 1)
    tail = w[L // 2:]
    for h in range(1, L // 4):
        if all(tail[i] == tail[i + h] for i in range(len(tail) - h)):
            return h
    return None

def parse(name):
    # m5d names: s<S1>_g<0 1 ... n-1 concatenated>_p0 ; returns S1, n, g-preperiod
    m = re.match(r's([0-9-]+)_g([0-9]+)_p([0-9]+)', name)
    S = [int(x) for x in m.group(1).split('-')]
    g = m.group(2)
    for k in range(1, 40):
        if ''.join(str(i) for i in range(k)) == g:
            return S, k, int(m.group(3))
    raise ValueError(name)

COMP = set(open('m11/t260_lemmaR_comp/comp5d.txt').read().split()) | {
    's1-2-3-6-8_g0122300_p0', 's1-3-4-10_g00112230413041522001132403140213320011322_p24',
    's1-3-5-8_g001122330410213203_p10', 's3-5-6-7-8_g00112233041520314_p12', 's6-7-8_g0120120123_p0'}
rows = []
def tailp(path):
    try:
        return json.load(open(path)).get('tail_periods')
    except Exception:
        return None
for l in open('m5d/results/census.jsonl'):
    r = json.loads(l); f = r.get('fit') or {}
    if f.get('kind') != 'sqrt':
        continue
    nm = r['name']
    cls = [(c['t_k'], c['w_k']) for c in f['classes']]
    A = {Fr(re.match(r'\s*([0-9./]+)k\^2', t).group(1)) for t, w in cls}
    B = {int(re.search(r'\+\s*([0-9]+)k', w).group(1)) for t, w in cls}
    S, n, gp = parse(nm)
    rows.append(('m5d', nm, f['q'], A, B, tailp('m5d/out/s2b/' + nm + '.json'), S, n, gp))
for l in open('m5a/walls_exact.jsonl'):
    j = json.loads(l); nm = j['tag'].split(':')[-1]
    A = {Fr(c['t_k']['a2']) for c in j['classes']}
    B = {int(c['w_k']['a1']) for c in j['classes']}
    rows.append(('m5a', nm, j['q'], A, B, tailp(j['files']['summary']), j['S1'], j['g']['per'], j['g']['pre']))

print('| src | wall | COMP | n | gpre | h | p (tail) | q_cls | lam=2A | B | B=p? | lam/B | h/n | lam/B = h/n? | (lam/B)/(h/n) | 2B^2/lam |')
print('|' + '---|' * 16)
stats = {'B=p': 0, 'lam=hB/n': 0, 'N': 0, 'classes_differ': 0}
for src, nm, q, A, B, tp, S, n, gp in rows:
    h = heap_period(S)
    if len(A) > 1 or len(B) > 1:
        stats['classes_differ'] += 1
    a = min(A); b = min(B); lam = 2 * a
    p = tp[0] if tp and len(tp) == 1 else tp
    r1 = (lam / b); r2 = Fr(h, n)
    stats['N'] += 1; stats['B=p'] += (b == p); stats['lam=hB/n'] += (r1 == r2)
    print('| %s | %s | %s | %d | %d | %d | %s | %d | %s | %d | %s | %s | %s | %s | %s | %.3f |' % (
        src, nm[:34], 'C' if nm in COMP else '', n, gp, h, p, q, lam, b, b == p, r1, r2, r1 == r2, r1 / r2,
        float(2 * b * b / lam)) + ('' if len(A) == 1 and len(B) == 1 else ' CLASSES DIFFER A=%s B=%s' % (sorted(A), sorted(B))))
print(stats)
