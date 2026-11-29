#!/usr/bin/env python3
"""model.py : T100 obstruction model. A table W(a,b) = W(b,a) over a finite alphabet, of the same shape as the rule
with m = 1:   W(a,b) = f(W(a-1,b), W(a,b-1))  for b > a,   W(a,a) = fdiag(W(a-1,a))   (the left neighbour of a
diagonal cell is the mirror of the cell below it), and W(-1,b) = OUT. Rows R_a(d) = W(a,a+d). The functions f and
fdiag below never see a, b or d. The script fills the table by exactly this recursion and measures the edge, the
records, (BD), the marks and the Q-defect counts (NF.md s3).
Run from the repo root:  nice .venv/bin/python -I m11/t100_nf/model.py [A]        (default A = 200000)"""
import sys, json, time
import numpy as np

# a cell is (base, ptr, part, cbase, cptr, tau)
#  base: '.', 'X' (permanent mark), 'E' (edge)       ptr: 0/1 (the pointer)      part: 0, 'L', 'M' (left-moving particle)
#  cbase, cptr: base and ptr of the cell below (so that the right neighbour can read "previous row, same d")
#  tau: in-row state, 0 idle, 's' signal, 's2','s1' signal carrying the pointer, 'sE' put the edge here,
#       'sR' signal that must put a new pointer, 'i1','i2','i3' row 0 only
OUT = "OUT"
BLANK = ('.', 0, 0, '.', 0, 0)

def fdiag(below):
    if below == OUT: return ('.', 0, 0, '.', 0, 'i1')
    tau = {'L': 's', 'M': 'sR', 0: 0}[below[2]]
    return ('.', 0, 0, below[0], below[1], tau)

def f(below, left):
    tin = left[5]
    if below == OUT:                                   # row 0: the word  . M . E . . .
        if tin == 'i1': return ('.', 0, 'M', '.', 0, 'i2')
        if tin == 'i2': return ('.', 0, 0, '.', 0, 'i3')
        if tin == 'i3': return ('E', 0, 0, '.', 0, 0)
        return BLANK
    pb, pp = left[3], left[4]                          # previous row, same d
    nb, npt, npart = below[0], below[1], below[2]      # previous row, d+1
    c = (nb, npt)
    if tin == 0:   return (pb, pp, npart) + c + (0,)   # idle: marks, pointer, edge stay; the particle moves left
    if tin == 'sE': return ('E', 0, 0) + c + (0,)
    if tin == 'sR': return (pb, 1, 0) + c + ('s',)     # new pointer here (d = 1)
    if tin == 's':
        if pb == 'E': return ('.', 0, 'L') + c + ('sE',)        # bounce: edge one step right, particle L
        if pp:        return (pb, 0, 0) + c + ('s2',)           # pick the pointer up
        return (pb, pp, 0) + c + ('s',)
    if tin == 's2':
        if pb == 'E': return ('X', 0, 'M') + c + ('sE',)        # pointer caught the edge: mark, particle M
        return (pb, 0, 0) + c + ('s1',)
    if tin == 's1':
        if pb == 'E': return ('X', 0, 'M') + c + ('sE',)
        return (pb, 1, 0) + c + ('s',)                          # put the pointer down two cells further
    raise ValueError(tin)

def run(A, Qs=(1, 2, 6, 30), gap=32):
    t0 = time.process_time()
    ids = {OUT: 0, BLANK: 1}; cells = [OUT, BLANK]; memo = {}; dmemo = {}
    def cid(c):
        i = ids.get(c)
        if i is None: i = ids[c] = len(cells); cells.append(c)
        return i
    prev = None; plen = 8                              # previous row as a list of ids, d = 0..plen-1
    e = np.zeros(A, np.int32); mu = np.zeros(A, np.int32); delta = {Q: np.zeros(A, np.int32) for Q in Qs}
    ncl = np.zeros(A, np.int32); nmark = np.zeros(A, np.int32); marks = []; sig_rows = []
    for a in range(A):
        L = plen + 3; row = [0] * L
        b = 0 if prev is None else prev[1]
        k = dmemo.get(b)
        if k is None: k = dmemo[b] = cid(fdiag(cells[b]))
        row[0] = k
        for d in range(1, L):
            b = 0 if prev is None else (prev[d + 1] if d + 1 < plen else 1)
            key = (b, k); k2 = memo.get(key)
            if k2 is None: k2 = memo[key] = cid(f(cells[b], cells[k]))
            row[d] = k = k2
        assert row[-1] == 1 and row[-2] == 1 and row[-3] == 1, "window too short"
        x = np.array(row, np.int32); nz = np.flatnonzero(x != 1); last = int(nz[-1]) if len(nz) else -1
        mu[a] = last + 1
        ed = [d for d in nz if cells[row[d]][0] == 'E']; assert len(ed) == 1; e[a] = ed[0]
        mk = [int(d) for d in nz if cells[row[d]][0] == 'X']; nmark[a] = len(mk)
        if len(mk) > len(marks): marks = mk
        if cells[row[0]][5] in ('s', 'sR'): sig_rows.append(a)
        xx = np.concatenate([x, np.ones(max(Qs) + 1, np.int32)])
        for Q in Qs:
            df = np.flatnonzero(xx[:L] != xx[Q:L + Q]); delta[Q][a] = len(df)
            if Q == 1: ncl[a] = 1 + int((np.diff(df) > gap).sum()) if len(df) else 0
        prev = row[:last + 2]; plen = len(prev)
        while plen < 3: prev.append(1); plen += 1
    # records
    Mb = np.maximum.accumulate(mu); rec = np.flatnonzero(np.diff(Mb) > 0) + 1
    d2 = np.diff(rec, 2)
    # event-level recurrence (NF.md s3.2): marks at 3*2^k - 1; signal rows a_{J+1} = a_J + e_J
    pm = [3 * 2 ** k - 1 for k in range(1, 40) if 3 * 2 ** k - 1 < int(e[-1])]
    pe = 3; pa = 1; psig = []
    while pa < A: psig.append(pa); pa += pe; pe += 1
    out = dict(A=A, alphabet=len(cells) - 1, f_pairs=len(memo), edge_end=int(e[-1]), Mbar_end=int(Mb[-1]),
               Mbar2_over_a=round(float(Mb[-1]) ** 2 / A, 4),
               mu_minus_edge=sorted(set((mu - e).tolist())), BD_max=int((Mb - mu).max()),
               n_records=len(rec), rec_jump_sizes=sorted(set(np.diff(Mb)[rec - 1].tolist())),
               rec_second_diff=sorted(set(d2.tolist())), first_records=rec[:6].tolist(),
               marks=marks, marks_predicted=pm, marks_match=(marks == pm),
               signal_rows_match=(sig_rows == psig), n_signal_rows=len(sig_rows))
    qs = [0, A // 16, A // 4, A // 2, 3 * A // 4, A]
    out["delta_max_by_part"] = {str(Q): [int(delta[Q][qs[i]:qs[i + 1]].max()) for i in range(5)] for Q in Qs}
    out["delta_min_by_part"] = {str(Q): [int(delta[Q][qs[i]:qs[i + 1]].min()) for i in range(5)] for Q in Qs}
    out["clusters_gap%d_max_by_part" % gap] = [int(ncl[qs[i]:qs[i + 1]].max()) for i in range(5)]
    out["clusters_min_by_part"] = [int(ncl[qs[i]:qs[i + 1]].min()) for i in range(5)]
    out["parts"] = qs; out["cpu"] = round(time.process_time() - t0, 1)
    return out

if __name__ == "__main__":
    A = int(sys.argv[1]) if len(sys.argv) > 1 else 200000
    print(json.dumps(run(A)))
