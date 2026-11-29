"""prove.py: computer-assisted part of the E1 proof (see PROOF.md).
C0  P1 = 8x8 tile T: T satisfies P1's defining recursion on [0,16)^2 (covers every residue class with and without boundary).
C1  rows a < 16: brute rows are 64-periodic in b from B16 on; Q(a, .) := that periodic extension.
C2  Q (law.q_formula for a >= 16, C1 for a < 16, symmetric) satisfies P0's recursion
      rows a < 48 for all b in [0, BASE_END]  (equation 512-periodic in b beyond B_PER, so this covers all b);
      rows of level k = 6..KMAX for all b in [0, 3L]  (covers every b-type of the type lemma; also L-periodic beyond L+16).
C3  Q equals the brute table on rows 0..119 x [0,4200] (sanity; not needed for the proof)."""
import numpy as np, sys
from law import q_formula
S0, S1 = (1, 3, 4, 5, 6), (1, 4)
g = lambda x: (x % 8) // 2
P2 = lambda a, b: g(a) == g(b)
N = 4201; BR = np.fromfile("e1.0", np.uint8).reshape(N, N).astype(bool); BR1 = np.fromfile("e1.1", np.uint8).reshape(N, N).astype(bool)
T = BR1[:8, :8].copy(); P1 = lambda a, b: bool(T[a % 8, b % 8])
ok = True
# C0
for a in range(16):
    for b in range(16):
        v = (not P2(a, b)) and not any(s <= a and P1(a - s, b) for s in S1) and not any(s <= b and P1(a, b - s) for s in S1)
        if v != P1(a, b): ok = False; print("C0 FAIL", a, b)
print("C0 P1 tile recursion on [0,16)^2:", "PASS" if ok else "FAIL"); assert (T == T.T).all()
# C1
B16 = 200
for a in range(16):
    row = BR[a]
    if not (row[B16:N - 64] == row[B16 + 64:N]).all(): ok = False; print("C1 FAIL row", a)
print("C1 rows <16 64-periodic from", B16, ":", "PASS" if ok else "FAIL")
def Q(a, b):
    if b < a: a, b = b, a
    if a < 16:
        if b >= N - 64: b = B16 + (b - B16) % 64
        return bool(BR[a, b])
    return q_formula(a, b)
def eq(a, b):
    v = (not P1(a, b)) and not any(s <= a and Q(a - s, b) for s in S0) and not any(s <= b and Q(a, b - s) for s in S0)
    return v == Q(a, b)
# C2 base: rows < 48; formula rows of level <= 5 are periodic (period L | 512) for b >= L + 10 <= 522; rows < 16 from B16.
B_PER = 522 + 6; BASE_END = B_PER + 512 + 64
bad = [(a, b) for a in range(48) for b in range(BASE_END + 1) if not eq(a, b)]
print("C2 base rows 0..47, b in [0,%d]: failures %d" % (BASE_END, len(bad)), bad[:5]); ok &= not bad
KMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 10
for k in range(6, KMAX + 1):
    L = 1 << (k + 4)
    bad = [(a, b) for a in range(8 * k, 8 * k + 8) for b in range(3 * L + 1) if not eq(a, b)]
    print("C2 level k=%d (rows %d..%d), b in [0,3L=%d]: failures %d" % (k, 8 * k, 8 * k + 7, 3 * L, len(bad)), bad[:5], flush=True); ok &= not bad
# C3
mm = sum(Q(a, b) != BR[a, b] for a in range(0, 120) for b in range(N))
print("C3 Q vs brute, rows 0..119, b in [0,4200]: mismatches", mm); ok &= mm == 0
print("ALL PASS" if ok else "SOME FAIL")
