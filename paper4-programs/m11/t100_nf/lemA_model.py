#!/usr/bin/env python3
"""lemA_model.py : T100. Checks AS.md Lemma A (insertion commutes with the next-row map) on the model table of
model.py, with m = 1, Q = 1: for every row a < A and every maximal clean run [al, be) of R_a with al >= 1 and
length >= 4, and t in (1, 2, 7): N(Ins(R_a; al, be, t)) is compared with Ins(R_{a+1}; d, d+1, t) for the first
clean column d of R_{a+1} in [al, be-1) (skipped if there is none).
Run from the repo root:  nice .venv/bin/python -I m11/t100_nf/lemA_model.py [A]      (default 6000)"""
import sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from model import f, fdiag, OUT, BLANK

def nxt(row):                                         # row: list of cells, blank beyond its end
    L = len(row) + 3; out = [fdiag(row[1] if len(row) > 1 else BLANK)]
    for d in range(1, L): out.append(f(row[d + 1] if d + 1 < len(row) else BLANK, out[-1]))
    return out
def trim(r):
    r = list(r)
    while r and r[-1] == BLANK: r.pop()
    return r
def ins(x, al, t): return x[:al] + [x[al]] * t + x[al:]   # x is constant on [al, be+1): insertion of t columns

A = int(sys.argv[1]) if len(sys.argv) > 1 else 6000
row = [fdiag(OUT)]
for d in range(1, 8): row.append(f(OUT, row[-1]))
tests = bad = skipped = 0
for a in range(A):
    x = row + [BLANK] * 4; rho = nxt(row); r = rho + [BLANK] * 12
    d = 1
    while d < len(row):
        e = d
        while e < len(row) and x[e] == x[e + 1]: e += 1
        if e - d >= 4:                                # clean run [d, e)
            c = next((k for k in range(d, e - 1) if r[k] == r[k + 1]), None)
            if c is None: skipped += 1
            else:
                for t in (1, 2, 7):
                    tests += 1
                    if trim(nxt(ins(x, d, t))) != trim(ins(r, c, t)): bad += 1
        d = e + 1
    row = trim(rho)
    while len(row) < 3: row.append(BLANK)
print(json.dumps(dict(A=A, tests=tests, mismatches=bad, runs_without_clean_column=skipped)))
