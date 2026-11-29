#!/usr/bin/env python3
"""model_fd.py : T114 obstruction table (FD.md s2). A symmetric table W(a,b) = W(b,a) of rule shape with m = 1, n = 1:
   W(a,b) = f(W(a-1,b), W(a,b-1)) for b > a,   W(a,a) = fdiag(W(a-1,a)),   W(-1,b) = OUT.   Rows R_a(d) = W(a,a+d).
f and fdiag never see a, b or d; f is total on Gamma x Gamma (Gamma = all 1701 field combinations).
One particle runs between the diagonal and the edge, one column per row in both directions. The cells left of the
edge are painted ('o'). When the particle reaches the edge, the edge moves one column right and, in that row only,
a flash runs from the new edge to infinity. The flash propagates over unpainted cells and dies on painted ones.
Measures: edge, records (EQ), (BD) = (BD_E), Q-defect counts (NF), the successor relation of tail states and of run
states (FD), the flash rows (FA' tail half), and (SY) for the two periodic states (brute force over Gamma).
Run from the repo root:  nice .venv/bin/python -I m11/t114_fd/model_fd.py [A]      (default A = 200000)"""
import sys, json, time, itertools
import numpy as np

# a cell is (base, part, cbase, cpart, ccpart, tau)
#  base: '.', 'o' (painted), 'E' (edge)        part: 0, 'L', 'R' (the particle and its direction)
#  cbase, cpart: base and part of the cell below, so that the right neighbour reads "previous row, same d" (P)
#  ccpart: cpart of the left neighbour, so that the right neighbour reads the part of "previous row, d-1" (PP)
#  tau: in-row state. 0 idle, 'r' put the particle here (d = 1), 'sE' put the edge here, 'f' flash, 'i1','i2','i3' row 0
OUT = "OUT"
BASES = ('.', 'o', 'E'); PARTS = (0, 'L', 'R'); TAUS = (0, 'r', 'sE', 'f', 'i1', 'i2', 'i3')
BLANK = ('.', 0, '.', 0, 0, 0)
FLASH = ('.', 0, '.', 0, 0, 'f')
PAINT = ('o', 0, 'o', 0, 0, 0)

def fdiag(below):
    if below == OUT: return ('o', 0, '.', 0, 0, 'i1')
    if below == BLANK or below == FLASH: return below      # never on the diagonal; makes f*(x,x) = fdiag(x) consistent (T118 issue 1)
    return ('o', 0, below[0], below[1], 0, 'r' if below[1] == 'L' else 0)

def f(below, left):
    tin = left[5]
    if below == OUT:                                   # row 0: the word  o L o E . . .
        if tin == 'i1': return ('o', 'L', '.', 0, 0, 'i2')
        if tin == 'i2': return ('o', 0, '.', 0, 0, 'i3')
        if tin == 'i3': return ('E', 0, '.', 0, 0, 0)
        return BLANK
    pb = left[2]; pppart = left[4]                     # previous row: base at d, part at d-1
    nb, npart = below[0], below[1]                     # previous row, d+1
    c = (nb, npart, left[3])
    if tin == 'sE': return ('E', 0) + c + ('f',)       # new edge; the flash starts
    if tin == 'f' and pb == '.': return ('.', 0) + c + ('f',)      # the flash runs over unpainted cells only
    if tin == 'r': return (pb, 'R') + c + (0,)         # the particle leaves the diagonal
    if tin != 'f' and pppart == 'R' and pb == 'E': return ('o', 'L') + c + ('sE',)   # bounce at the edge
    part = 'L' if npart == 'L' else ('R' if (pppart == 'R' and pb == 'o') else 0)
    return (pb, part) + c + (0,)

def sy_check(x):
    """in-row recursion over a constant state: T(y) = f(x, y) on all of Gamma. Returns (L with T^L constant or None,
    periodic points of T as {cycle length: count})."""
    G = list(itertools.product(BASES, PARTS, BASES, PARTS, PARTS, TAUS))
    img = set(G); L = None
    for t in range(1, 40):
        img = {f(x, y) for y in img}
        if len(img) == 1: L = t; break
    cyc = {}
    for y in img:
        z = f(x, y); k = 1
        while z != y and k < 50: z = f(x, z); k += 1
        if z == y: cyc[k] = cyc.get(k, 0) + 1
    return L, cyc, sorted(map(repr, img)) if len(img) <= 4 else len(img)

def run(A, Qs=(1, 2, 6, 30)):
    t0 = time.process_time()
    ids = {OUT: 0, BLANK: 1, FLASH: 2}; cells = [OUT, BLANK, FLASH]; memo = {}; dmemo = {}
    def cid(c):
        i = ids.get(c)
        if i is None: i = ids[c] = len(cells); cells.append(c)
        return i
    prev = None; ptail = 0                              # previous row (list of ids) and the id of its constant tail
    e = np.zeros(A, np.int32); mu = np.zeros(A, np.int32); delta = {Q: np.zeros(A, np.int32) for Q in Qs}
    tails = np.zeros(A, np.int8); diag_rows = []; runs = []
    PAD = max(Qs) + 8
    for a in range(A):
        plen = 8 if prev is None else len(prev)
        L = plen + PAD; row = [0] * L
        def below(d):
            if prev is None: return 0
            return prev[d] if d < plen else ptail
        b = below(1); k = dmemo.get(b)
        if k is None: k = dmemo[b] = cid(fdiag(cells[b]))
        row[0] = k
        for d in range(1, L):
            b = below(d + 1); key = (b, k); k2 = memo.get(key)
            if k2 is None: k2 = memo[key] = cid(f(cells[b], cells[k]))
            row[d] = k = k2
        t = row[-1]; assert t in (1, 2) and all(v == t for v in row[-PAD:]), "tail not constant"
        x = np.array(row, np.int32); nz = np.flatnonzero(x != t); last = int(nz[-1]) if len(nz) else -1
        mu[a] = last + 1; tails[a] = t
        ed = [d for d in range(last + 1) if cells[row[d]][0] == 'E']; assert len(ed) == 1; e[a] = ed[0]
        if cells[row[0]][5] == 'r': diag_rows.append(a)
        for Q in Qs:
            delta[Q][a] = int(np.count_nonzero(x[:L - Q] != x[Q:L]))
        # maximal constant stretches of length >= 12 inside [1, edge): (start, end, cell id)
        rr = []; s0 = 1
        for d in range(2, int(e[a]) + 1):
            if d == e[a] or row[d] != row[s0]:
                if d - s0 >= 12: rr.append((s0, d, row[s0]))
                s0 = d
        runs.append(rr)
        prev = row[:last + 2]; ptail = t
    Mb = np.maximum.accumulate(mu); rec = np.flatnonzero(np.diff(Mb) > 0) + 1; d2 = np.diff(rec, 2)
    pe = 3; pa = 1; pdiag = []
    while pa < A: pdiag.append(pa); pa += 2 * pe - 1; pe += 1          # a_{J+1} = a_J + 2 e_J - 1  (FD.md s2)
    qs = [0, A // 16, A // 4, A // 2, 3 * A // 4, A]
    out = dict(A=A, alphabet_occurring=len(cells) - 1, f_pairs=len(memo), edge_end=int(e[-1]), Mbar_end=int(Mb[-1]),
               Mbar2_over_a=round(float(Mb[-1]) ** 2 / A, 4), mu_minus_edge=sorted(set((mu - e).tolist())),
               BD_max=int((Mb - mu).max()),            # m = 1: the strip is one row, E_a = mu(a), so this is (BD_E) too
               n_records=len(rec), rec_jump_sizes=sorted(set(np.diff(Mb)[rec - 1].tolist())),
               rec_second_diff=sorted(set(d2.tolist())), first_records=rec[:6].tolist(),
               diag_rows_match=(diag_rows == pdiag), n_diag_rows=len(diag_rows))
    out["delta_max_by_part"] = {str(Q): [int(delta[Q][qs[i]:qs[i + 1]].max()) for i in range(5)] for Q in Qs}
    out["delta_min_by_part"] = {str(Q): [int(delta[Q][qs[i]:qs[i + 1]].min()) for i in range(5)] for Q in Qs}
    name = {1: "BLANK", 2: "FLASH"}; succ = []
    for i in range(5):                                  # (FD), tail: successor counts of the tail state, per part
        lo, hi = qs[i], min(qs[i + 1], A - 1); c = {}
        for u, v in zip(tails[lo:hi].tolist(), tails[lo + 1:hi + 1].tolist()):
            kk = name[u] + ">" + name[v]; c[kk] = c.get(kk, 0) + 1
        succ.append(c)
    out["tail_successors_by_part"] = succ
    fl = np.flatnonzero(tails == 2)
    out["flash_rows_are_record_rows"] = (fl.tolist() == rec.tolist())
    out["flash_gaps_last5"] = np.diff(fl)[-5:].tolist()
    rs = {}; nr = {}                                    # (FD), runs: successor relation of run states, descendants = overlap >= 6
    for a in range(qs[1], A - 1):
        nr[len(runs[a])] = nr.get(len(runs[a]), 0) + 1
        for (g0, g1, u) in runs[a]:
            for (h0, h1, v) in runs[a + 1]:
                if min(g1, h1) - max(g0, h0) >= 6:
                    kk = ("PAINT" if cells[u] == PAINT else repr(cells[u])) + ">" + ("PAINT" if cells[v] == PAINT else repr(cells[v]))
                    rs[kk] = rs.get(kk, 0) + 1
    out["run_successors"] = rs; out["long_runs_per_row"] = {str(k): v for k, v in sorted(nr.items())}
    for nm, x in (("PAINT", PAINT), ("BLANK", BLANK)):
        L, cyc, img = sy_check(x); out["sy_" + nm] = dict(L=L, periodic_points_by_cycle_length=cyc, eventual_image=img)
    out["parts"] = qs; out["cpu"] = round(time.process_time() - t0, 1)
    return out

if __name__ == "__main__":
    A = int(sys.argv[1]) if len(sys.argv) > 1 else 200000
    print(json.dumps(run(A)))
