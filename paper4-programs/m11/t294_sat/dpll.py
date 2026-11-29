"""dpll.py : exact SAT queries on the bulk rule of wall 2 (S1 = {1,2,4,7,9,10,12}, n = 7, Q = 154) over a phase P.
The search itself is cdcl.c (backtracking + unit propagation + clause learning, exact; conflict limit -> UNDECIDED).
Here: CNF builders for (a) the band certificate SH_{w,T}(P) (same box, read sets, legality, margins and free outside
reads as ../t293_SH/prop.py + front.py band mode) and (b) time-periodic band solutions. Rule cell x:
 illegal (n | d): x = 0;  else  x <-> AND over reads (1 - read),  i.e. (x v r1 v .. v r14) and (-x v -ri).
Run from the repo root: nice .venv/bin/python -I m11/t294_sat/dpll.py  (self-test: SH_w vs prop.py)."""
import os, sys, subprocess, numpy as np
H = os.path.dirname(os.path.abspath(__file__)); T293 = os.path.join(H, "..", "t293_SH")
S = [1, 2, 4, 7, 9, 10, 12]; n = 7; m = 12; Q = 154
READS = [(-s, s) for s in S] + [(0, -s) for s in S]   # (row offset, col offset)

def load(name):
    pat = np.load(os.path.join(T293, "pat_w2_%s.npy" % name)).astype(np.int8)
    a0 = int(open(os.path.join(T293, "pat_w2_%s.a0" % name)).read()); tau = len(pat)
    sym = [(t, s) for t in range(tau) for s in range(Q) if all((np.roll(pat[k], -s) == pat[(k + t) % tau]).all() for k in range(tau))]
    seen = set(); classes = []
    for t in range(tau):
        for b in range(Q):
            if (t, b) in seen: continue
            classes.append((t, b))
            for (dt, ds) in sym: seen.add(((t + dt) % tau, (b - ds) % Q))
    return pat, a0, tau, classes

def solve(nv, clauses, limit=0, timeout=None):
    """clauses: flat int array, 0-terminated. returns ('SAT', model str) | ('UNSAT', None) | ('UNDECIDED', None)"""
    buf = np.concatenate([np.array([nv, limit], dtype=np.int32), clauses.astype(np.int32)]).astype('<i4').tobytes()
    p = subprocess.run([os.path.join(H, "cdcl")], input=buf, capture_output=True, timeout=timeout)
    o = p.stdout.decode().split("\n")
    return o[0], (o[1] if o[0] == "SAT" else None)

def rule_clauses(X, Rd, legal):
    """X: (N,) var ids of rule cells, Rd: (N,14) read var ids, legal: (N,) bool."""
    out = [(-X[~legal])[:, None], np.zeros(int((~legal).sum()), dtype=np.int64)[:, None]]
    out = [np.concatenate(out, axis=1).ravel()]
    Xl, Rl = X[legal], Rd[legal]; N = len(Xl)
    big = np.concatenate([Xl[:, None], Rl, np.zeros((N, 1), dtype=np.int64)], axis=1).ravel()
    bi = np.stack([np.repeat(-Xl, 14), -Rl.ravel(), np.zeros(N * 14, dtype=np.int64)], axis=1).ravel()
    return np.concatenate(out + [big, bi])

def band_query(pat, a0, tau, t, b, w, T):
    """SH_{w,T} exact query: exists completion with the band's last m rows differing from P somewhere?"""
    NR = T + m; b0 = 3000 + b; b1 = b0 + w; dlo, dhi = b0 - 2 * m, b1 + 2 * m; W = dhi - dlo
    G = (1 + np.arange((NR + m) * (W + 2 * m))).reshape(NR + m, W + 2 * m)       # rows -m.., cols dlo-m..
    a = np.arange(NR)[:, None]; d = np.arange(dlo, dhi)[None, :]
    P = pat[(t + a) % tau, d % Q]
    X = G[m:m + NR, m:m + W]; Rd = np.stack([G[m + dr:m + dr + NR, m + dc:m + dc + W] for dr, dc in READS], axis=-1)
    legal = np.broadcast_to((d % n) != 0, (NR, W))
    cl = [rule_clauses(X.ravel(), Rd.reshape(-1, 14), legal.ravel())]
    forced = np.ones((NR, W), bool); forced[:, 2 * m:2 * m + w] = False
    fx = X[forced]; fv = P[forced]
    cl.append(np.stack([np.where(fv == 1, fx, -fx), np.zeros(len(fx), dtype=np.int64)], axis=1).ravel())
    bx = X[NR - m:, 2 * m:2 * m + w]; bp = P[NR - m:, 2 * m:2 * m + w]
    cl.append(np.concatenate([np.where(bp == 1, -bx, bx).ravel(), [0]]))        # some band cell != P
    return int(G.max()), np.concatenate(cl)

def periodic_query(pat, a0, tau, t, b, w, p):
    """time-periodic (period p rows, tau | p) band solution: P on margins, != P somewhere in the band."""
    b0 = 3000 + b; b1 = b0 + w; dlo, dhi = b0 - 2 * m, b1 + 2 * m; W = dhi - dlo
    G = (1 + np.arange(p * W)).reshape(p, W)
    P = pat[(t + np.arange(p)[:, None]) % tau, np.arange(dlo, dhi)[None, :] % Q]
    cols = np.arange(m, W - m)                                                    # rule cells [b0-m, b1+m)
    r = np.arange(p)[:, None]
    X = G[:, cols]
    Rd = np.stack([G[(r + dr) % p, (cols + dc)[None, :]] for dr, dc in READS], axis=-1)
    legal = np.broadcast_to(((np.arange(dlo, dhi)[cols]) % n != 0)[None, :], X.shape)
    cl = [rule_clauses(X.ravel(), Rd.reshape(-1, 14), legal.ravel())]
    forced = np.ones((p, W), bool); forced[:, 2 * m:2 * m + w] = False
    fx = G[forced]; fv = P[forced]
    cl.append(np.stack([np.where(fv == 1, fx, -fx), np.zeros(len(fx), dtype=np.int64)], axis=1).ravel())
    bx = G[:, 2 * m:2 * m + w]; bp = P[:, 2 * m:2 * m + w]
    cl.append(np.concatenate([np.where(bp == 1, -bx, bx).ravel(), [0]]))
    return p * W, np.concatenate(cl), P

def check_periodic(model, P, w, p, t, b, pat, tau):
    """independent check: extend by P to a wide window, rows unrolled 3 periods, verify the bulk rule on every cell."""
    W = len(model) // p; X = np.array([c == '1' for c in model], dtype=np.int8).reshape(p, W)
    b0 = 3000 + b; dlo = b0 - 2 * m; EXT = 3 * m
    cols = np.arange(dlo - EXT, dlo + W + EXT); rows = np.arange(3 * p)
    Y = pat[(t + rows[:, None]) % tau, cols[None, :] % Q].astype(np.int8)
    Y[:, EXT:EXT + W] = X[rows % p]
    bad = 0
    for a in range(m, 3 * p):
        for j in range(m, len(cols) - m):
            d = cols[j]
            v = 0 if d % n == 0 else int(all(Y[a - s, j + s] == 0 and Y[a, j - s] == 0 for s in S))
            bad += v != Y[a, j]
    return int(bad)

if __name__ == "__main__":
    # self-test: SH_w exact query must say UNSAT for every class with w <= w*_UP (R 22, L 27, F 29), T = 60
    import time
    for name, ws in (("R", 22), ("L", 27), ("F", 29)):
        pat, a0, tau, classes = load(name); t0 = time.time(); res = {}
        for (t, b) in classes[:12]:
            nv, cl = band_query(pat, a0, tau, t, b, ws, 60)
            r = solve(nv, cl, 500000)[0]; res[r] = res.get(r, 0) + 1
        print(name, "w=", ws, res, round(time.time() - t0, 1), "s", flush=True)
