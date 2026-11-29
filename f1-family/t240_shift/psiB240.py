"""psiB240.py NLIST : the closed form Psi^B of era B of the k = 1 band of the F1 true table X, and the check X == Psi^B on the
periods P = 3N+1 .. 4N-2 (rows hP <= a < hP + h), all blocks J < 6N.  Johnny Paglino, 2026-11-28.  Track T240.

Relative coordinates as in psiA240: a = hP + i, 0 <= i <= n+1, t = J - i, b = 3N + 1 - P (now 0 >= b >= -(N-3): the bar of
era A has left the period through its top and moves up the sheet of the NEXT period, at row beta = h + b - 1 of this one).
Blocks are combs C(label) except on two diagonal tracks of blocks W(m) = {r >= 1: (r = m mod 3, r <= m) or (r = m+1 mod 3,
r >= m+7)} (a comb with a gap of 7):
   upper track t = T = b + 2N - 1, rows 0 <= i <= n-2:  W(n - 6 + 2b);     lower track t = tau = b - 5 (all rows):  W(n - 8 + 2b).
  LEFT(i, t), t <= -2:
     t <= -(N+5):  oddl(t + h + 2) if i >= beta, else 2(h+t);     -2 at t = -(N+4);   -3 at t = -(N+3);
     -(N+2) <= t < tau: oddl(t+2);   t = tau: W(n-8+2b);   tau < t <= -5: 2(t+N+3);   -2 at t = -4;  -3 at t = -3;  -1 at t = -2
  rows 0 <= i <= n-1:
     t <= -2: LEFT;   -1 <= t <= N-2: oddl(t+2);   t = N-1: -2
     i <= n-2:  -3 at t = N;  F for N+1 <= t < T;  W(n-6+2b) at t = T;  2(t-N) for T < t <= 2N-2;  -2 at t = 2N-1 (if T < 2N-1);
                -3 at t = 2N;  F for t >= 2N+1
     i = n-1:   2(t-N) for N <= t <= 2N-2;  -2 at t = 2N-1;  -3 at t = 2N;  F for t >= 2N+1
  row i = n:    t <= -2: LEFT;  -1 <= t <= N-2: oddl(t+2);  t >= N-1: F
  row i = n+1:  t <= -2: LEFT;  -1 <= t <= 2N-2: oddl(t+2); t >= 2N-1: F
Shift relation read off Psi^B: X(a + h, J) = X(a, J) except on the two tracks and the bar row beta, which move by
(h - 1, -1): the tracks drift one block left per period, the bar one row up."""
import sys, os, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np, lib240 as Q
from lib240 import Fform, C
from psiA240 import oddl, Flab

def W(n, m): r = np.arange(n); return (r >= 1) & ((((r - m) % 3 == 0) & (r <= m)) | (((r - m - 1) % 3 == 0) & (r >= m + 7)))
def psiB(n, b, i, J):
    """('C', label) or ('W', m)."""
    N = (n - 1) // 2; h = n + 2; t = J - i; T = b + 2 * N - 1; tau = b - 5; beta = h + b - 1
    if t <= -2:
        if t <= -(N + 5): return ("C", oddl(n, t + h + 2) if i >= beta else 2 * (h + t))
        if t == -(N + 4): return ("C", -2)
        if t == -(N + 3): return ("C", -3)
        if t < tau: return ("C", oddl(n, t + 2))
        if t == tau: return ("W", n - 8 + 2 * b)
        if t <= -5: return ("C", 2 * (t + N + 3))
        return ("C", {-4: -2, -3: -3, -2: -1}[t])
    if i == n: return ("C", oddl(n, t + 2) if t <= N - 2 else Flab(n, i, J))
    if i == n + 1: return ("C", oddl(n, t + 2) if t <= 2 * N - 2 else Flab(n, i, J))
    if t <= N - 2: return ("C", oddl(n, t + 2))
    if t == N - 1: return ("C", -2)
    if i <= n - 2:
        if t == N: return ("C", -3)
        if t < T: return ("C", Flab(n, i, J))
        if t == T: return ("W", n - 6 + 2 * b)
    if t <= 2 * N - 2: return ("C", 2 * (t - N))
    if t == 2 * N - 1: return ("C", -2)
    if t == 2 * N: return ("C", -3)
    return ("C", Flab(n, i, J))
def cells(n, kv):
    k, v = kv
    return W(n, v) if k == "W" else Fform.comb(np.full(n, v), np.arange(n), n)
def run(n):
    t0 = time.process_time(); N = (n - 1) // 2; h = n + 2; J1 = 6 * N
    X = Q.xblocks(n, h * (4 * N + 1), J1); byP = {}
    for P in range(3 * N, 4 * N + 1):
        b = 3 * N + 1 - P; byP[P] = sum((X[h * P + i, J] != cells(n, psiB(n, b, i, J))).any() for i in range(h) for J in range(J1))
    era = sum(v for P, v in byP.items() if 3 * N + 1 <= P <= 4 * N - 2)
    print("n=%d era B periods P = %d..%d (rows %d..%d): X != Psi^B on %d blocks | controls: period %d: %d, period %d: %d, period %d: %d"
          " | cpu %.1fs maxrss %.0f MB" % (n, 3 * N + 1, 4 * N - 2, h * (3 * N + 1), h * (4 * N - 1) - 1, era, 3 * N, byP[3 * N],
          4 * N - 1, byP[4 * N - 1], 4 * N, byP[4 * N], time.process_time() - t0, C.mem()), flush=True)
    return era == 0
if __name__ == "__main__":
    for n in map(int, sys.argv[1].split(",")): run(n)
