"""Own check of the mode-0 game rule for my Q: exhaustive at low levels, sampled at very high levels, and
an own test of the type lemma (type map built at k=6, then applied to samples at k = 7, 9, 20, 30, 45, 64, 100)."""
import random, sys
from myq import Q, R0, p1, S0
random.seed(20261129)
ok = True
# 1. exhaustive: rows 0..47 for b <= 1104 ; b<a included
bad = [(a, b) for a in range(48) for b in range(1105) if R0(a, b) != Q(a, b)]
print("rows 0..47, b in [0,1104]: failures", len(bad), bad[:5]); ok &= not bad
# periodicity premise of Step A, checked directly rather than argued: all reads for b>=528 are 512-periodic
bad = [(a, b) for a in range(48) for b in range(522, 1700) if Q(a, b) != Q(a, b + 512)]
print("rows 0..47 512-periodic from b=522 (window to 1700):", not bad, bad[:3]); ok &= not bad
KX = int(sys.argv[1]) if len(sys.argv) > 1 else 11
for k in range(2, KX + 1):
    L = 2 ** (k + 4)
    bad = [(a, b) for a in range(8 * k, 8 * k + 8) for b in range(3 * L + 40) if R0(a, b) != Q(a, b)]
    print("level %d exhaustive b in [0,3L+40): failures %d" % (k, len(bad)), bad[:5], flush=True); ok &= not bad
# 2. sampled at high levels
def samples(k, a, nrand):
    L = 2 ** (k + 4); Lq = L // 4; out = set()
    out.update(range(0, 400)); out.update(range(max(0, a - 80), a + 120))
    for j in range(0, 41):                       # every multiple of Lq/2 up to 5L, +-48
        out.update(range(max(0, j * Lq // 2 - 48), j * Lq // 2 + 49))
    for _ in range(40):                          # far multiples of Lq, +-48
        base = random.randrange(5, 2 ** 40) * Lq
        out.update(range(base - 48, base + 49))
    for _ in range(nrand):
        out.add(random.randrange(0, 16 * L)); out.add(random.randrange(0, 2 ** (k + 60)))
        out.add(random.randrange(0, a + 1)); out.add(random.randrange(0, 2 * Lq))
    return out
for k in (12, 13, 16, 20, 30, 45, 64, 100, 257):
    n = fails = 0
    for r in range(8):
        a = 8 * k + r
        for b in samples(k, a, 20000):
            n += 1
            if R0(a, b) != Q(a, b):
                fails += 1
                if fails < 5: print("  FAIL k", k, "a", a, "b", b)
    print("level %d sampled: %d points, failures %d" % (k, n, fails), flush=True); ok &= fails == 0
# 3. type lemma, own implementation
def typ(k, a, b):
    Lq = 2 ** (k + 2); n = (2 * b + Lq) // (2 * Lq); c0 = b - n * Lq
    assert -Lq // 2 <= c0 < Lq // 2
    return (a & 7, n if n <= 4 else 5 + n % 4, c0 if abs(c0) <= 20 else (c0 > 0, b & 7), b - a if (n == 0 and b - a <= 20) else None)
def view(a, b): return (Q(a, b), p1(a, b)) + tuple(Q(a - s, b) for s in S0) + tuple(Q(a, b - s) for s in S0)
ref = {}; func = True
L6 = 2 ** 10
for a in range(48, 56):
    for b in range(a, 3 * L6 + 1):
        t = typ(6, a, b); v = view(a, b)
        if ref.setdefault(t, v) != v: func = False
print("k=6: %d types on [a,3L], view a function of type: %s" % (len(ref), func)); ok &= func
# types at k=6 beyond 3L add nothing
extra = {typ(6, a, b) for a in range(48, 56) for b in range(3 * L6, 12 * L6)} - set(ref)
print("k=6: types on (3L,12L] not seen on [a,3L]:", len(extra)); ok &= not extra
for k in (7, 9, 20, 30, 45, 64, 100, 257):
    seen = set(); miss = diff = n = 0
    for r in range(8):
        a = 8 * k + r
        for b in samples(k, a, 20000):
            if b < a: continue
            n += 1; t = typ(k, a, b); seen.add(t)
            if t not in ref: miss += 1
            elif ref[t] != view(a, b):
                diff += 1
                if diff < 5: print("  DIFF k", k, "a", a, "b", b, t)
    print("level %d: %d sampled b>=a, types hit %d/%d, unknown types %d, views differing from k=6 map %d" % (k, n, len(seen), len(ref), miss, diff), flush=True)
    ok &= miss == 0 and diff == 0
# is the type as stated minimal-ish?  (information only) try weaker windows
for win in (20, 12, 11, 10, 8):
    def typw(k, a, b):
        Lq = 2 ** (k + 2); n = (2 * b + Lq) // (2 * Lq); c0 = b - n * Lq
        return (a & 7, n if n <= 4 else 5 + n % 4, c0 if abs(c0) <= win else (c0 > 0, b & 7), b - a if (n == 0 and b - a <= win) else None)
    m = {}; f = True
    for a in range(48, 56):
        for b in range(a, 3 * L6 + 1):
            if m.setdefault(typw(6, a, b), view(a, b)) != view(a, b): f = False
    print("  window %d: function of type at k=6: %s (%d types)" % (win, f, len(m)))
print("ALL OK" if ok else "FAILURES")
