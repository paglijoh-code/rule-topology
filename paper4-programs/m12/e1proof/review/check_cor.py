"""Corollaries read off (a) my Q, k = 2..13, and (b) the raw strip brute force (no closed form), rows 0..127.
row(a)[d] = P0(a, a+d).  p = least period of the tail, pre = least d0 with row[d] = row[d+p] for all d >= d0."""
import sys, numpy as np
from myq import Q
def ppre(row, L, lo, hi):
    """least p | L with row[d]==row[d+p] on [lo,hi); then pre by scanning down from lo. row is a bool array."""
    for p in sorted(d for d in range(1, L + 1) if L % d == 0):
        if (row[lo:hi] == row[lo + p:hi + p]).all(): break
    neq = np.nonzero(row[:lo] != row[p:lo + p])[0]
    return p, (int(neq[-1]) + 1 if len(neq) else 0)
def expect(a):
    k, r = a >> 3, a & 7; L = 2 ** (k + 4)
    return (L if r in (2, 3, 5, 6) else 8), {7: L - 8 * k - 4, 2: L // 2 - 8 * k + 2}.get(r, 0)
ok = True
# (b) brute strip
SP, A, B = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]); W = B + 1
st0 = np.fromfile(SP + ".0", np.uint8).reshape(A, W).astype(bool)
M = 0; small = []
for a in range(A - 8):          # top level left out: the strip is only 3L wide there, too short for the period window
    k = a >> 3; L = 2 ** (k + 4) if a >= 16 else 64
    row = st0[a, a:]
    p, pre = ppre(row, L, 2 * L, 4 * L if a >= 16 else 100000)
    M = max(M, pre)
    if a < 16: small.append((a, p, pre)); continue
    r = a & 7
    eM = (L - 8 * k - 4) if r == 7 else (L // 2 - 8 * k + 4)
    if (p, pre) != expect(a) or (k >= 3 and M != eM) :
        ok = False; print("BRUTE row", a, "p,pre", (p, pre), "expected", expect(a), "M", M, "eM", eM)
    if k == 2: print("  k=2 row", a, "p,pre", (p, pre), "running M incl. rows<16:", M, "| formula M:", eM)
print("rows <16 from brute (a, least period, pre):", small)
print("brute strip rows 16..%d: periods, pre, M (M including rows <16; k>=3):" % (A - 9), "PASS" if ok else "FAIL")
# (a) from Q
okq = True
for k in range(2, 14):
    L = 2 ** (k + 4)
    for r in range(8):
        a = 8 * k + r
        row = np.array([Q(a, a + d) for d in range(4 * L)])
        got = ppre(row, L, 2 * L, 3 * L)
        if got != expect(a): okq = False; print("Q row", a, got, expect(a))
print("Q rows k=2..13: periods and pre:", "PASS" if okq else "FAIL")
