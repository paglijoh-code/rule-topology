"""psi243.py NLIST [P0 P1] : closed form Psi2 of era 2 (periods P = N-1 .. 2N-1, s = P - (N-1) = 0 .. N) of the k = 1
band of the F1 true table, and its block-by-block check against the true X (default P0 = N-1, P1 = 2N-1; blocks
0 <= J < 5N+5).  Johnny Paglino, 2026-11-28.  Track T243.

Notation: n = 6M+5, N = (n-1)/2, h = n+2, row a = P h + i (0 <= i <= n+1), block J, t = J - i, b = 3N+1-P = 2N+2-s,
T = 2N+1-s (upper track), tau = -3-s (lower track), C(m) = Fform.comb, W(m) = C(m) with gap 7, oddl(k) = (2k mod (n-1)) - 1,
F = T235's F (psi235.Fb), Cw(m) = C(m + h) when m < -3 (the label read mod h).
Psi2_0 (P = N-1) is T241's Psi_{N-1} (psiP241.psiP) except row n+1 for t >= -1, which is Psi2a's.
Psi2_s, 1 <= s <= N, is Psi2a with two row corrections.  Psi2a(i, J):
  t >= -1, rows i <= n-1:  t <= N-2: C(2t) if i < b else C(oddl(t+2));  t = N-1: C(-2);  t = N: C(-3);  N < t < T: F;
                           t = T: W(n-2-2s);  T < t <= 2N-2: C(2(t-N));  t = 2N-1: C(-2);  t = 2N: C(-3);  t > 2N: F.
  t >= -1, rows n, n+1:    C(oddl(t+2)) for t <= N-2 (s = N: t <= 2N-2, and row n has C(2(t-N)) for N-1 <= t <= 2N-2); F after.
  t <= -2 (first match):   s = N, i >= 5, -2-N <= t: C(oddl(t+2));  t = -2: C(-1);  i >= N+2, t = tau: W(n-4-2s) (s = N: C(-3));
                           t = -3, i >= 5: C(-3);  t = -4, i >= 5: C(-2);  tau < t <= -5, J >= n-4-P: C(2(t+N+3));
                           else T241's Psi_P without its track (top, copy rows, bars, triangle, row n+1 cells), with the bar
                           and triangle labels read mod h (Cw).
  Row 0: the cells r = n-2k with k >= max(1, s-1), J+k = 2 mod 3, J+k <= N+1 (J <= N-4 if k = 1) are removed.
  Row n+1, J <= N-2: with st = 2 max(J, n-3-P) + 6, the cells r <= st-4 (and r = st-2 when J < n-3-P, J+P = 0 mod 3) are
  Psi2a's; the others are r >= st with r = -J mod 3.
"""
import sys, os, time
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(H, "../t241_period"))
import numpy as np, psiP241 as S
comb = S.comb; C = S.C
def oddl(n, k): return (2 * k) % (n - 1) - 1
def W(n, m): r = np.arange(n); return (r >= 1) & ((((r - m) % 3 == 0) & (r <= m)) | (((r - m - 1) % 3 == 0) & (r >= m + 7)))
def Fb(n, i, J): return S.P5.Fb(n, i, J)
def psi2(n, P, i, J):
    N = (n - 1) // 2; s = P - (N - 1); r = np.arange(n)
    if s == 0:                                   # period N-1: era-1 Psi_{N-1}, row n+1 right part from era 2
        if i == n + 1 and J - i >= -1: return psi2a(n, P, i, J)
        return S.psiP(n, P, i, J)
    out = psi2a(n, P, i, J).copy()
    if i == 0:
        for k in range(max(1, s - 1), N + 2):
            if (J + k) % 3 == 2 and J + k <= N + 1 and (k > 1 or J <= N - 4) and n - 2 * k >= 1: out[n - 2 * k] = False
    if i == n + 1 and J <= N - 2:
        st = 2 * max(J, n - 3 - P) + 6
        out = np.where((r <= st - 4) | ((r == st - 2) & (J < n - 3 - P) & ((J + P) % 3 == 0)), out, (r >= st) & (r % 3 == (-J) % 3)) & (r >= 1)
    return out
def psi2a(n, P, i, J):
    N = (n - 1) // 2; s = P - (N - 1); b = 3 * N + 1 - P; T = 2 * N + 1 - s; tau = -3 - s; t = J - i
    if t >= -1:
        if i <= n - 1:
            if t <= N - 2:
                if i < b: return comb(n, 2 * t)
                return comb(n, oddl(n, t + 2))
            if t == N - 1: return comb(n, -2)
            if t == N: return comb(n, -3)
            if t < T: return Fb(n, i, J)
            if t == T: return W(n, n - 2 - 2 * s)
            if t <= 2 * N - 2: return comb(n, 2 * (t - N))
            if t == 2 * N - 1: return comb(n, -2)
            if t == 2 * N: return comb(n, -3)
            return Fb(n, i, J)
        if s == N and i == n and N - 1 <= t <= 2 * N - 2: return comb(n, 2 * (t - N))
        if t <= (N - 2 if s < N else 2 * N - 2): return comb(n, oddl(n, t + 2))
        return Fb(n, i, J)
    if s == N and i >= 5 and -2 - N <= t <= -2: return comb(n, oddl(n, t + 2))   # period 2N-1
    if t == -2: return comb(n, -1)
    if i >= N + 2 and t == tau: return W(n, n - 4 - 2 * s) if s < N else comb(n, -3)
    if t == -3 and i >= 5: return comb(n, -3)
    if t == -4 and i >= 5: return comb(n, -2)
    if t <= -5 and t > tau and J >= n - 4 - P: return comb(n, 2 * (t + N + 3))
    return left1(n, P, i, J)
def combw(n, m):
    while m < -3: m += n + 2
    return comb(n, m)
def left1(n, P, i, J):
    """psiP241.psiP without the era-1 track (items 2-6 of its docstring), at any P."""
    N = (n - 1) // 2; G = S.G
    if i <= n:
        out = S.P5.top(n, i, J).copy(); g0 = G(n, i)
        for j in range(0, n):
            if i == n - 4 - 6 * j and P >= 2 + 3 * j:
                if J <= N - 4 - 3 * j: out = comb(n, G(n, i) + 3 + 2 * J).copy(); g0 += 3
                elif J == N - 3 - 3 * j: out = comb(n, -1).copy(); g0 += 3
        x = n - 6 - 2 * (i - (n + 1 - P))
        if n + 1 - P <= i and N + 2 - P <= J <= n - 3 - P and g0 + 2 * J > x + 2:
            out = combw(n, x + (1, 0, 2)[(J - (N + 2 - P)) % 3]).copy()
        if n - 2 - P <= J <= n - 4 and i >= J + 4: out = combw(n, 2 * (J - i) + n + 2).copy()
    else:
        out = S.P5.psi(n, n + 1, J).copy()
        for k in range(1, P + 1):
            if (J - 1 + k) % 3 == 0 and J <= n - 4 - k: out[n - 1 - 2 * k] = True
            if (J - 2 + k) % 3 == 0 and N + 3 - k <= J <= n - 3 - k: out[n - 2 - 2 * k] = True
    if i == 0:
        for k in range(1, P + 1):
            rho = N - 4 if k == 1 else N + 1 - k
            if (J - 2 + k) % 3 == 0 and J <= rho and 0 <= n - 2 * k: out[n - 2 * k] = False
    return out
def run(n, P0=None, P1=None, show=40):
    t0 = time.process_time(); N = (n - 1) // 2; h = n + 2; J1 = 5 * N + 5
    P0 = N - 1 if P0 is None else P0; P1 = 2 * N - 1 if P1 is None else P1
    X = C.xcells(n, (P1 + 1) * h, n * J1).reshape((P1 + 1) * h, J1, n); tot = 0
    for P in range(P0, P1 + 1):
        out = []; c = 0
        for i in range(h):
            bad = [J - i for J in range(J1) if (X[h * P + i, J] != psi2(n, P, i, J)).any()]
            c += len(bad)
            if bad: out.append("i%d:%s" % (i, ",".join(map(str, bad)) if len(bad) < 10 else "%d..%d(%d)" % (min(bad), max(bad), len(bad))))
        tot += c
        print("n %d P %d s %d: %d | %s" % (n, P, P - N + 1, c, " ".join(out[:show])))
    print("n=%d total mismatching blocks %d | cpu %.1fs" % (n, tot, time.process_time() - t0), flush=True)
if __name__ == "__main__":
    a = sys.argv
    for n in map(int, a[1].split(",")): run(n, *(int(x) for x in a[2:4]))
