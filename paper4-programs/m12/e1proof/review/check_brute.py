"""Q (my transcription) against (1) my own strip brute force, rows 0..A-1 x cols 0..B, (2) the authors' e1.0/e1.1 on all of [0,4200]^2."""
import sys, numpy as np
from myq import Q, p1, TILE, SMALL0
SP = sys.argv[1]; A = int(sys.argv[2]); B = int(sys.argv[3]); W = B + 1
st0 = np.fromfile(SP + ".0", np.uint8).reshape(A, W).astype(bool)
st1 = np.fromfile(SP + ".1", np.uint8).reshape(A, W).astype(bool)
ok = True
# Lemma 2 on the strip: mode 1 = tile
T = np.array(TILE, bool); assert (T == T.T).all()
want = np.tile(T, (A // 8, W // 8 + 1))[:, :W]
print("strip mode 1 == 8x8 tile on %d x %d:" % (A, W), (st1 == want).all()); ok &= bool((st1 == want).all())
# rows < 16: periodic 64 from 200 on the whole strip; least preperiod
for a in range(16):
    row = st0[a]
    per = (row[200:W - 64] == row[264:W]).all(); ok &= bool(per)
    if not per: print("row", a, "not 64-periodic from 200")
    assert list(row[:2000]) == SMALL0[a]
print("strip rows <16 are 64-periodic on [200,%d]:" % B, ok)
print("strip[:A,:A] symmetric:", (st0[:, :A] == st0[:, :A].T).all()); ok &= bool((st0[:, :A] == st0[:, :A].T).all())
def qvec(a, b):
    k, r = a >> 3, a & 7; L = 1 << (k + 4); h = L >> 1
    m = b // L; t = b - m * L; e = b & 7
    if r in (0, 1, 4): return e == r
    if r == 5: return (t == L - 2) | ((e == 5) & (t != L - 3))
    if r == 6: return (t == L - 1) | ((e == 6) & (t != L - 2))
    if r == 7: return (b == L - 2) | ((b < L - 2) & (e == 7)) | ((e == 2) & (b >= L + 10))
    if r == 3: return (t == h - 3) | ((e == 3) & (t >= 3) & (t <= h - 5))
    z = (m == 0)
    return (t == L - 3) | (z & (((e == 2) & (b <= h + 2)) | ((e == 3) & (b >= h + 11) & (b <= L - 5)))) \
        | (~z & (((e == 7) & (t >= 7) & (t <= h - 9)) | ((e == 3) & (t >= h + 3) & (t <= L - 5))))
import random; random.seed(1)
tot = 0
for a in range(16, A):
    b = np.arange(a, W, dtype=np.int64); v = qvec(a, b)
    for bb in random.sample(range(a, W), 300): assert bool(v[bb - a]) == Q(a, bb)   # vector form == scalar form
    mm = int((v != st0[a, a:]).sum()); tot += mm
    if mm: print("row", a, "mismatches", mm, "first b", a + int(np.argmax(v != st0[a, a:])))
print("Q vs own strip brute, rows 16..%d, b in [a,%d]: mismatches %d" % (A - 1, B, tot)); ok &= tot == 0
# authors' tables, full square both triangles
N = 4201
e0 = np.fromfile("../e1.0", np.uint8).reshape(N, N).astype(bool); e1 = np.fromfile("../e1.1", np.uint8).reshape(N, N).astype(bool)
print("e1.0 symmetric:", (e0 == e0.T).all(), " e1.1 == tile:", (e1 == np.tile(T, (N // 8 + 1, N // 8 + 1))[:N, :N]).all())
print("e1.0[:A,:] == own strip:", (e0[:A, :] == st0[:, :N]).all())
tot = 0
for a in range(N):
    if a < 16: v = np.array([Q(a, bb) for bb in range(a, N)])
    else: v = qvec(a, np.arange(a, N, dtype=object) if a > 400 else np.arange(a, N, dtype=np.int64)) if a <= 400 else np.array([Q(a, bb) for bb in range(a, N)])
    tot += int((v != e0[a, a:]).sum())
print("Q vs e1.0, all rows 0..4200, b in [a,4200]: mismatches", tot); ok &= tot == 0
print("ALL OK" if ok else "FAILURES")
