"""psi238.py NLIST : a closed form Psi2 of the true table X of F1 on rows 0 <= a <= 3n+3 (= rows a < 2m + h), all d >= 0,
extending T235's Psi (rows a < 2m) by one period, and the check X == Psi2 on rows a < 2m+h, blocks J < 6N.
Johnny Paglino, 2026-11-28.  Track T238.

Blocks (a, J), d = nJ + r, N = (n-1)/2, h = n+2, C(m) = Fform.comb.  Rows a <= 2n+1: Psi2 = psi235.psi.
Row 2n+2 (= h + n):  Psi(n, J), except for N+1 <= J <= n-4:  J = 0 (mod 3): C(n-5);  J = 1 (mod 3): C(n-6).
Row 2n+3 (= h + n+1): Psi(n+1, J), plus the cell n-3 when J = 0 (mod 3), J <= n-5, plus the cell n-4 when J = 1 (mod 3),
  N+1 <= J <= n-4.
Rows a = 2h + i, 0 <= i <= n-1:  Psi(h + i, J), except
  track J = a-h-N-5:  K = {3 <= r <= n-8, r = 0 (mod 3)} u {n-1};
  track J = a-h-N-4:  C(-2)  (Psi has T = C(-2) minus {n-3} there);
  row i = 0, J = 0 (mod 3), J <= N-2:  {3 <= r <= 2J-3, r = 0} u {2J+1 <= r <= n-7, r = 1} u {n-1}  (mod 3);
  row i = n-4, J <= N-3:  C(5+2J) for J <= N-4, C(-1) at J = N-3;
  row i = n-1, N <= J <= n-5:  J = 2 (mod 3): C(n-5);  J = 0 (mod 3): C(n-6).
Psi2 = F for J >= Fs2(a): Fs2(2n+2) = n-1, Fs2(2n+3) = n, Fs2(2h+i) = a-h-N-2 (by inspection)."""
import sys, os, time
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H)
sys.path.insert(0, os.path.join(H, "../t235_corner")); sys.path.insert(0, os.path.join(H, "../t32_F1wall"))
import numpy as np
import psi235 as P, corner235 as C
comb = P.comb
def psi2(n, a, J):
    N = (n - 1) // 2; h = n + 2; r = np.arange(n)
    if a <= 2 * n + 1: return P.psi(n, a, J)
    if a == 2 * n + 2:
        if N + 1 <= J <= n - 4 and J % 3 == 0: return comb(n, n - 5)
        if N + 1 <= J <= n - 4 and J % 3 == 1: return comb(n, n - 6)
        return P.psi(n, n, J)
    if a == 2 * n + 3:
        c = P.psi(n, n + 1, J).copy()
        if J % 3 == 0 and J <= n - 5: c[n - 3] = True
        if J % 3 == 1 and N + 1 <= J <= n - 4: c[n - 4] = True
        return c
    i = a - 2 * h; assert 0 <= i <= n - 1
    if J == a - h - N - 5: return ((r >= 3) & (r <= n - 8) & (r % 3 == 0)) | (r == n - 1)
    if J == a - h - N - 4: return comb(n, -2)
    if i == 0 and J % 3 == 0 and J <= N - 2:
        return ((r >= 3) & (r <= 2 * J - 3) & (r % 3 == 0)) | ((r >= 2 * J + 1) & (r <= n - 7) & (r % 3 == 1)) | (r == n - 1)
    if i == n - 4 and J <= N - 3: return comb(n, 5 + 2 * J) if J <= N - 4 else comb(n, -1)
    if i == n - 1 and N <= J <= n - 5 and J % 3 == 2: return comb(n, n - 5)
    if i == n - 1 and N <= J <= n - 5 and J % 3 == 0: return comb(n, n - 6)
    return P.psi(n, a - h, J)
def run(n):
    t = time.process_time(); N = (n - 1) // 2; A = 3 * n + 4; JB = 6 * N; Dt = n * JB
    X = C.xcells(n, A, Dt); bad = []; ref = []
    for a in range(A):
        for J in range(JB - 1):
            v = X[a, n * J:n * J + n]
            if (v != psi2(n, a, J)).any(): bad.append((a, J))
            if a >= 2 * n + 2 and 4 * N <= J < 5 * N and (v != P.Fb(n, a, J)).any(): ref.append((a, J))
    print("n=%d rows a < 2m+h, blocks J < %d: X != Psi2 on %d blocks %s | REF box X != F: %d | cpu %.1fs maxrss %.0f MB"
          % (n, JB - 1, len(bad), bad[:8], len(ref), time.process_time() - t, C.mem()), flush=True)
    return not bad
if __name__ == "__main__":
    for n in map(int, sys.argv[1].split(",")): run(n)
