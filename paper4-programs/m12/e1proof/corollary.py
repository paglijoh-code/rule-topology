"""Corollaries from Q for levels k = 2..KMAX: least period p(a) of row a's tail and pre(a) (first d from which
row r(a,d) = Q(a,a+d) is p-periodic), compared with the closed forms in PROOF.md."""
import sys
from prove import Q
KMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 12
ok = True; M = 0
pre16 = []
for a in range(16):   # rows < 16 (64-periodic from b = 200): seed the running max M (review finding 1)
    row = [Q(a, a + d) for d in range(1200)]
    p = next(p for p in range(1, 65) if 64 % p == 0 and all(row[d] == row[d + p] for d in range(400, 1100)))
    pre16.append(next(d0 for d0 in range(1100, -1, -1) if d0 == 0 or row[d0 - 1] != row[d0 - 1 + p]))
M = max(pre16); print("pre on rows 0..15:", pre16)
for k in range(2, KMAX + 1):
    L = 1 << (k + 4)
    for r in range(8):
        a = 8 * k + r; W = 4 * L
        row = [Q(a, a + d) for d in range(W + L)]
        p = next(p for p in range(1, L + 1) if L % p == 0 and all(row[d] == row[d + p] for d in range(2 * L, W)))
        pre = next(d0 for d0 in range(W, -1, -1) if d0 == 0 or row[d0 - 1] != row[d0 - 1 + p])
        ep = L if r in (2, 3, 5, 6) else 8
        epre = {7: L - 8 * k - 4, 2: L // 2 - 8 * k + 2}.get(r, 0)
        M = max(M, pre)
        eM = L - 8 * k - 4 if r == 7 else L // 2 - 8 * k + 4
        if (p, pre) != (ep, epre) or (k >= 3 and M != eM): ok = False; print("k", k, "r", r, "p", p, ep, "pre", pre, epre, "M", M, eM)
print("corollaries k=2..%d:" % KMAX, "PASS" if ok else "FAIL")
