"""persist.py hitfile [C]: insert a task-2 hit into a table that is exactly the phase P (rows A.., columns 0..D) and
evolve the TRUE rule on the difference set with pert.py's Evo (m11/t291_nf/pert.py) for C rows (default 4000).
Reports heal row, or persistence with the last span and the maximal span, and whether row a's difference equals the
hit's difference (periodic). No mirror/wall effects (defect is at column ~3000)."""
import sys, os, json
import numpy as np
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H)
T291 = os.path.join(H, "..", "t291_nf")
sys.path.insert(0, T291); sys.path.insert(0, os.path.join(H, "..", "t37_product")); sys.path.insert(0, os.path.join(H, "..", "t81_as"))
import pert, dpll
S, n, m, Q = dpll.S, dpll.n, dpll.m, dpll.Q

def run(path, C=4000):
    lines = open(path).read().split("\n"); hd = lines[0].split(); rows = [l for l in lines[1:] if l]
    name = hd[2]; w = int(hd[4]); p = int(hd[6]); t = int(hd[8]); b = int(hd[10])
    pat, a0, tau, _ = dpll.load(name); col0 = 3000 + b - 2 * m; Wd = len(rows[0])
    A = 1000; D = 3400; N = A + C + 5
    # table row a <-> hit row r = (a - a0 - t) mod p ; P(a, d) = pat[(a - a0) % tau, d % Q]
    a_idx = (np.arange(N) - a0) % tau
    R = pat[a_idx][:, np.arange(D) % Q].astype(np.uint8)
    # hit rows aligned so that table row a uses hit row r with (t + r) = (a - a0) mod tau  -> r = (a - a0 - t) mod p
    hit = np.array([[int(c) for c in r] for r in rows], dtype=np.uint8)
    diff = {}
    for a in range(A - m + 1, A + 1):
        r = (a - a0 - t) % p
        # need hit row index r consistent with P phase: (t + r) % tau == (a - a0) % tau  (holds as tau | p)
        dr = {col0 + j: int(hit[r, j]) for j in range(Wd) if hit[r, j] != R[a, col0 + j]}
        if dr: diff[a] = dr
    ev = pert.Evo(R, S, n); first = diff.copy(); empty = 0; maxw = 0; span = None; mism = 0; t_heal = None
    for a in range(A + 1, A + C + 1):
        nd = ev.step(diff, a)
        if nd is None: return dict(file=os.path.basename(path), result="escape")
        exp = {col0 + j: int(hit[(a - a0 - t) % p, j]) for j in range(Wd) if hit[(a - a0 - t) % p, j] != R[a, col0 + j]}
        if nd != exp: mism += 1
        if nd: diff[a] = nd
        diff.pop(a - m - 1, None)
        if nd:
            empty = 0; span = (a - A, min(nd), max(nd)); maxw = max(maxw, max(nd) - min(nd) + 1)
        else:
            empty += 1
            if empty >= m: t_heal = a - m - A; break
    return dict(file=os.path.basename(path), result="heal" if t_heal is not None else "PERSISTS", t_heal=t_heal, last_span=span,
                maxw=maxw, rows_differing_from_hit=mism)

if __name__ == "__main__":
    print(json.dumps(run(sys.argv[1], int(sys.argv[2]) if len(sys.argv) > 2 else 4000)))
