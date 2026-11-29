"""sync.py : in-row synchronisation length of Psi_P (NOTES.md s3): least j such that all 2^m windows at the start of
a row segment give the same window after j columns (rows above = P), maximised over the start column mod Q and row phase."""
import sys, os, json, numpy as np
H = os.path.dirname(os.path.abspath(__file__))
S = [1, 2, 4, 7, 9, 10, 12]; n = 7; m = 12; Q = 154
name = sys.argv[1]; pat = np.load(os.path.join(H, "pat_w2_%s.npy" % name)).astype(np.int64); tau = len(pat)
N = 1 << m; worst = (0, None); fails = 0
for t in range(tau):
    for c0 in range(Q):
        W = np.array([[(x >> k) & 1 for k in range(m)] for x in range(N)], np.int64)   # x(c0-m+k)
        j = 0
        while len({tuple(r) for r in W}) > 1 and j < 2 * Q:
            d = c0 + j; legal = (d % n) != 0
            v = np.full(N, 1 if legal else 0, np.int64)
            if legal:
                for s in S: v &= (1 - W[:, m - s]) & (1 - pat[(t - s) % tau, (d + s) % Q])
            W = np.concatenate([W[:, 1:], v[:, None]], 1); j += 1
        if j >= 2 * Q: fails += 1
        if j > worst[0]: worst = (j, (t, c0))
print(json.dumps({"phase": name, "max_sync_len": worst[0], "at(t,c0)": worst[1], "nonsync_starts": fails}))
