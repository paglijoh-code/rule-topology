#!/usr/bin/env python3
"""ins.py : T81 direct check of the insertion lemma (AS.md Lemma A) on table strips.
Run from the repo root:  nice .venv/bin/python -I m11/t81_as/ins.py i0 i1 [A D]   (walls i0..i1-1; appends out_ins.jsonl)
For late rows a: take the strip (rows a-m..a-1), find its Q-defect-free gaps of length >= 3Q+4m, insert t = Q, 2Q, 5Q
columns of Q-periodic continuation in the middle of one gap, compute the next row of the stretched strip from the
rule alone (head cells d < m from the mirror cells, which lie inside the strip), and compare with the table row a
stretched at the same cut. Also checks (sanity) that the rule recomputes table row a from the unstretched strip."""
import sys, os, json, time
import numpy as np
H = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, H); sys.path.insert(0, os.path.join(H, "..", "t37_product"))
import prod, win
C = prod.C

def nextrow(strip, S, n):
    """strip[k] = row a-m+k (k = 0..m-1), each of length W. Returns row a on [0, W-m)."""
    m = max(S); W = strip.shape[1]; out = np.zeros(W - m, dtype=bool)
    up = np.ones(W - m, dtype=bool)
    for s in S: up &= ~strip[m - s, s:s + W - m]
    up &= (np.arange(W - m) % n != 0)
    for d in range(W - m):
        if not up[d]: continue
        v = True
        for s in S:
            if d >= s:
                if out[d - s]: v = False; break
            else:                      # mirror: W(a+d-s, a) = R[a+d-s][s-d], row a-(s-d), offset s-d
                if strip[m - (s - d), s - d]: v = False; break
        out[d] = v
    return out

def ins(x, c, t, Q):
    """insert t (multiple of Q) columns at cut c, copying the Q columns before c periodically."""
    blk = x[..., c - Q:c]; rep = np.concatenate([blk] * (t // Q), axis=-1)
    return np.concatenate([x[..., :c], rep, x[..., c:]], axis=-1)

def run(S, n, A, D):
    t0 = time.process_time()
    pp = prod.path(S, n, A, D); m = pp["m"]; R = pp["R"]; mu = pp["mu"]; P = pp["P"]; aF = pp["aF"]
    o = dict(S1=sorted(S), n=n, A=A, D=D, P=P)
    if not pp["q"]: o["cls"] = "window"; return o
    Mb = 0; Acut = min(pp["Ac"], len(mu))
    for a in range(aF, Acut):
        Mb = max(Mb, mu[a])
        if Mb + 2 * min(1260, D // 6) + 200 >= D: Acut = a; break
    a0 = max(aF, m); rows = np.linspace(a0 + (Acut - a0) // 2, Acut - 1, 40).astype(int)
    cov, Q = win.bestQ2(R, mu, P, rows, Mb, min(1260, D // 6)); o["Q"] = Q
    W = int(Mb) + 2 * Q + 4 * m
    tests = 0; bad = 0; sane_bad = 0; nogap = 0
    for a in range(Acut - 1, a0 + (Acut - a0) // 2, -max(1, (Acut - a0) // 2 // 60)):
        strip = R[a - m:a, :W]; row = R[a, :W - m]
        if not np.array_equal(nextrow(strip, S, n), row): sane_bad += 1
        full = R[a - m:a + 1, :W + Q]
        df = ~(full[:, :W] ^ full[:, Q:W + Q]).any(axis=0)          # d with all m+1 rows Q-periodic at d
        # maximal runs of df
        e = np.flatnonzero(np.diff(np.concatenate([[0], df.view(np.int8), [0]])))
        runs = [(int(e[i]), int(e[i + 1])) for i in range(0, len(e), 2) if e[i + 1] - e[i] >= 3 * Q + 4 * m and e[i] >= m]
        if not runs: nogap += 1; continue
        for (g0, g1) in runs:
            cut = (g0 + g1) // 2 + Q
            for t in (Q, 2 * Q, 5 * Q):
                s2 = ins(R[a - m:a, :W], cut, t, Q)
                got = nextrow(s2, S, n); want = ins(R[a, :W], cut, t, Q)[:len(got)]
                tests += 1; bad += int(not np.array_equal(got, want))
    o.update(tests=tests, bad=bad, sanity_bad=sane_bad, rows_without_gap=nogap, cpu=round(time.process_time() - t0, 1))
    return o

if __name__ == "__main__":
    i0, i1 = int(sys.argv[1]), int(sys.argv[2])
    A = int(sys.argv[3]) if len(sys.argv) > 3 else 60000; D = int(sys.argv[4]) if len(sys.argv) > 4 else 7000
    Lst = C.ff.walls()
    with open(os.path.join(H, "out_ins.jsonl"), "a") as f:
        for i in range(i0, i1):
            o = run(Lst[i][0], Lst[i][1], A, D); o["i"] = i
            f.write(json.dumps(o) + "\n"); f.flush(); print(o, flush=True)
