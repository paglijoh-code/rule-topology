"""realembed.py hitfile A C: rebuild the REAL wall-2 table (rows 0..A+C, columns 0..3000, as explore.py 2; nothing saved),
find the widest run of columns at row A where the table equals the hit's phase P (rows A-m+1..A all equal P), insert the
hit there (shifted by a multiple of Q) and evolve the TRUE rule on the difference set (pert.Evo) for C rows.
Prints heal / persists, the support of the difference per 500 rows, and the first row at which it exceeds 3x its start span."""
import sys, os, json, time
import numpy as np
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H)
sys.path.insert(0, os.path.join(H, "..", "t291_nf")); sys.path.insert(0, os.path.join(H, "..", "t37_product")); sys.path.insert(0, os.path.join(H, "..", "t81_as"))
import pert, prod, dpll
S, n, m, Q = dpll.S, dpll.n, dpll.m, dpll.Q
path, A, C = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
lines = open(path).read().split("\n"); hd = lines[0].split(); rows = [l for l in lines[1:] if l]
name = hd[2]; w = int(hd[4]); p = int(hd[6]); t = int(hd[8]); b = int(hd[10])
pat, a0, tau, _ = dpll.load(name); col0 = 3000 + b - 2 * m; Wd = len(rows[0])
t0 = time.time(); D = 3000
Sw, nw = prod.C.ff.walls()[2][:2]; Sw = sorted(Sw)
R = prod.C.ff.table(Sw, nw, A + C + 2, D); print("table", R.shape, round(time.time() - t0), "s", flush=True)
# columns where rows A-m+1..A equal P (phase index (a-a0)%tau, column d%Q)
ok = np.ones(D, bool)
for a in range(A - m + 1, A + 1): ok &= (R[a] == pat[(a - a0) % tau][np.arange(D) % Q])
runs = []; s = None
for d in list(range(D)) + [D]:
    if d < D and ok[d]:
        if s is None: s = d
    elif s is not None: runs.append((s, d)); s = None
lo, hi = max(runs, key=lambda r: r[1] - r[0]); print("widest P run at row", A, (lo, hi), flush=True)
mid = (lo + hi) // 2; c0 = col0 + Q * round((mid - Wd // 2 - col0) / Q)
hit = np.array([[int(c) for c in r] for r in rows], dtype=np.uint8)
diff = {}
for a in range(A - m + 1, A + 1):
    r = (a - a0 - t) % p
    dr = {c0 + j: int(hit[r, j]) for j in range(Wd) if hit[r, j] != R[a, c0 + j]}
    if dr: diff[a] = dr
ev = pert.Evo(R, S, n); empty = 0; span0 = None; maxw = 0; t_heal = None; grow = None; track = []; last = None
for a in range(A + 1, A + C + 1):
    nd = ev.step(diff, a)
    if nd is None: print(json.dumps(dict(result="escape", row=a - A))); break
    if nd: diff[a] = nd
    diff.pop(a - m - 1, None)
    if nd:
        empty = 0; lo_, hi_ = min(nd), max(nd); last = (a - A, lo_, hi_); maxw = max(maxw, hi_ - lo_ + 1)
        if span0 is None: span0 = hi_ - lo_ + 1
        if grow is None and hi_ - lo_ + 1 > 3 * span0 + 40: grow = a - A
        if (a - A) % 500 == 0: track.append((a - A, lo_, hi_))
    else:
        empty += 1
        if empty >= m: t_heal = a - m - A; break
print(json.dumps(dict(file=os.path.basename(path), c0=c0, run=[lo, hi], result="heal" if t_heal is not None else "persists", t_heal=t_heal,
                      last=last, maxw=maxw, first_growth_row=grow, track=track, cpu=round(time.time() - t0))))
