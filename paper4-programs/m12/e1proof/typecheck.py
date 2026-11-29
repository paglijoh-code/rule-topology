"""C4: empirical check of the type lemma (PROOF.md, Lemma 3) for levels k = 6..KMAX, all b in [0, 3L].
V(a,b) = (Q(a,b), P1(a,b), Q(a-s,b), Q(a,b-s) for s in S0) -- everything the recursion at (a,b) reads.
Checks: (i) V is a function of type(b) at each level; (ii) the map type -> V is the same at every level."""
import sys
from prove import Q, P1, S0
def typ(r, a, b, k):
    Lq = 1 << (k + 2); n = (b + Lq // 2) // Lq; c0 = b - n * Lq
    ncls = n if n <= 4 else 5 + n % 4
    ccls = c0 if abs(c0) <= 20 else ("+" if c0 > 0 else "-", b % 8)
    dcls = (b - a) if n == 0 and b - a <= 20 else None
    return (r, ncls, ccls, dcls)
def V(a, b): return (Q(a, b), P1(a, b)) + tuple(Q(a - s, b) for s in S0) + tuple(Q(a, b - s) for s in S0)
KMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 12
ref = None; ok = True
for k in range(6, KMAX + 1):
    L = 1 << (k + 4); m = {}
    for r in range(8):
        a = 8 * k + r
        for b in range(a, 3 * L + 1):
            t = typ(r, a, b, k); v = V(a, b)
            if m.setdefault(t, v) != v: ok = False; print("k", k, "type", t, "two views")
    if ref is None: ref = m
    same = m == ref
    ok &= same
    print("k=%d types %d, view a function of type: %s, same map as k=6: %s" % (k, len(m), ok, same), flush=True)
print("C4", "PASS" if ok else "FAIL")
