"""psi239.py NLIST : a closed form Psi3 of the true table X of F1 on rows 0 <= a <= 4n+5 (= rows a < 2m + 2h), all d >= 0,
extending T238's Psi2 (rows a < 2m + h) by one more period, and the check X == Psi3 on rows a < 2m+2h, blocks J < 7N.
Johnny Paglino, 2026-11-28.  Track T239.

Blocks (a, J), d = nJ + r, N = (n-1)/2, h = n+2, C(m) = Fform.comb, residues of J taken mod 3.  Rows a <= 3n+3: Psi3 = Psi2.
Row 3n+4 (= 2h + n):    Psi2(2n+2, J), except for N <= J <= n-5:  J = 2: C(n-7);  J = 0: C(n-8).
Row 3n+5 (= 2h + n+1):  Psi2(2n+3, J), plus the cell n-5 when J = 2, J <= n-6, plus the cell n-6 when J = 0, N+1 <= J <= n-5.
Rows a = 3h + i, 0 <= i <= n-1:  Psi2(a - h, J), except
  track J = a-2h-N-6:  C(n-10) minus {n-6};
  track J = a-2h-N-5:  C(n-5)  (Psi2(a-h) has K = C(n-8) minus {n-4} there);
  row i = 0, J = 2, J <= N-3:  C(2J-3) minus {n-6};
  row i = n-2, N-1 <= J <= n-6:  J = 1: C(n-5);  J = 2: C(n-6);
  row i = n-1, N-1 <= J <= n-6:  J = 1: C(n-7);  J = 2: C(n-8).
Psi3 = F for J >= Fs3(a): Fs3(3n+4) = n-1, Fs3(3n+5) = n, Fs3(3h+i) = a-2h-N-2 (by inspection: every exception is left of it)."""
import sys, os, time
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H)
for p in ("../t238_band1", "../t235_corner", "../t32_F1wall"): sys.path.insert(0, os.path.join(H, p))
import numpy as np
import psi238 as P2, psi235 as P, corner235 as C
comb = P.comb
def psi3(n, a, J):
    N = (n - 1) // 2; h = n + 2
    if a <= 3 * n + 3: return P2.psi2(n, a, J)
    if a == 3 * n + 4:
        if N <= J <= n - 5 and J % 3 == 2: return comb(n, n - 7)
        if N <= J <= n - 5 and J % 3 == 0: return comb(n, n - 8)
        return P2.psi2(n, 2 * n + 2, J)
    if a == 3 * n + 5:
        c = P2.psi2(n, 2 * n + 3, J).copy()
        if J % 3 == 2 and J <= n - 6: c[n - 5] = True
        if J % 3 == 0 and N + 1 <= J <= n - 5: c[n - 6] = True
        return c
    i = a - 3 * h; assert 0 <= i <= n - 1
    if J == a - 2 * h - N - 6: c = comb(n, n - 10); c[n - 6] = False; return c
    if J == a - 2 * h - N - 5: return comb(n, n - 5)
    if i == 0 and J % 3 == 2 and J <= N - 3: c = comb(n, 2 * J - 3); c[n - 6] = False; return c
    if i == n - 2 and N - 1 <= J <= n - 6 and J % 3 == 1: return comb(n, n - 5)
    if i == n - 2 and N - 1 <= J <= n - 6 and J % 3 == 2: return comb(n, n - 6)
    if i == n - 1 and N - 1 <= J <= n - 6 and J % 3 == 1: return comb(n, n - 7)
    if i == n - 1 and N - 1 <= J <= n - 6 and J % 3 == 2: return comb(n, n - 8)
    return P2.psi2(n, a - h, J)
def run(n):
    t = time.process_time(); N = (n - 1) // 2; A = 4 * n + 6; JB = 7 * N; Dt = n * JB
    X = C.xcells(n, A, Dt); bad = []
    for a in range(A):
        for J in range(JB - 1):
            if (X[a, n * J:n * J + n] != psi3(n, a, J)).any(): bad.append((a, J))
    print("n=%d rows a < 2m+2h, blocks J < %d: X != Psi3 on %d blocks %s | cpu %.1fs maxrss %.0f MB"
          % (n, JB - 1, len(bad), bad[:8], time.process_time() - t, C.mem()), flush=True)
    return not bad
if __name__ == "__main__":
    for n in map(int, sys.argv[1].split(",")): run(n)
