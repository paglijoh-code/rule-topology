"""dra.py : check (DR-a) for a phase P of wall 2 (NOTES.md s3). For each row phase t, with the m previous rows equal to P,
the in-row map Psi_P sends the window x(d-m..d-1) to x(d-m+Q..d-1+Q). (DR-a): its functional graph on all 2^m windows
has exactly one cycle, the fixed point P. Also reports max transient (blocks) to reach P."""
import sys, os, json, numpy as np
H = os.path.dirname(os.path.abspath(__file__))
S = [1, 2, 4, 7, 9, 10, 12]; n = 7; m = 12; Q = 154
name = sys.argv[1]; pat = np.load(os.path.join(H, "pat_w2_%s.npy" % name)).astype(np.int64); tau = len(pat)
N = 1 << m; res = []
for t in range(tau):
    # states: bits k=0..m-1 = x(d-m+k), start at column d0 = 0 (mod Q); window covers columns -m..-1
    X = np.zeros((N, m + Q), np.int64)
    for k in range(m): X[:, k] = (np.arange(N) >> k) & 1
    for j in range(Q):
        d = j; col = m + j
        legal = (d % n) != 0
        v = np.full(N, 1 if legal else 0, np.int64)
        if legal:
            for s in S:
                v &= 1 - X[:, col - s]                     # in-row read x(a, d-s)
                v &= 1 - pat[(t - s) % tau, (d + s) % Q]    # earlier-row read x(a-s, d+s) = P
        X[:, col] = v
    img = sum(X[:, Q + k] << k for k in range(m))
    pw = sum(int(pat[t, (Q - m + k) % Q]) << k for k in range(m))
    # cycles of the functional graph
    color = np.zeros(N, np.int64); cycles = []
    for s0 in range(N):
        if color[s0]: continue
        path = []; x = s0
        while color[x] == 0: color[x] = 1; path.append(x); x = img[x]
        if color[x] == 1:
            cyc = path[path.index(x):]; cycles.append(len(cyc) if len(cyc) > 1 else ("fix", int(cyc[0]) == pw))
        for y in path: color[y] = 2
    # max transient to the P window
    dist = np.full(N, -1); dist[pw] = 0; ch = True; k = 0
    while ch:
        ch = False; k += 1
        new = (dist == -1) & (dist[img] >= 0)
        if new.any(): dist[new] = dist[img[new]] + 1; ch = True
    res.append({"t": t, "img_pw_is_pw": int(img[pw]) == pw, "cycles": cycles, "unreached": int((dist < 0).sum()), "maxtrans": int(dist.max())})
    print(json.dumps(res[-1]), flush=True)
