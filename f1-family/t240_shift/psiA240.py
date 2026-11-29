"""psiA240.py NLIST : the closed form Psi^A of era A of the k = 1 band of the true table X of F1 = ({1,2,n,n+1}, n), and the
check X == Psi^A on the periods P = 2N .. 3N-1 (rows hP <= a < hP + h), all blocks J < 6N.
Johnny Paglino, 2026-11-28.  Track T240.

Relative coordinates: a = hP + i, 0 <= i <= n+1, t = J - i.  Bar row b = 3N + 1 - P (from N+2 down to 2); flag = [P >= 2N]
(the second bar, on row i = n-1).  Every block is a comb C(label) (Fform.comb); oddl(k) = (2k mod (n-1)) - 1.
  LEFT(t), t <= -2:   2(h+t) for t <= -(N+5);  -2 at t = -(N+4);  -3 at t = -(N+3);  oddl(t+2) for -(N+2) <= t <= -2.
  rows 0 <= i <= n-1:
     t <= -2: LEFT(t)
     -1 <= t <= N-2:  i >= b: oddl(t+2);   i < b: -2 at t = -1, 2t for t >= 0          (the bar is the row i = b)
     t = N-1: -2
     t >= N:  -3 at t = N and F for t >= N+1, except on row i = n-1 when flag:
              2(t-N) for N <= t <= 2N-2, -2 at t = 2N-1, -3 at t = 2N, F for t >= 2N+1
  row i = n:    t <= -2: LEFT(t);  -1 <= t <= N-2: oddl(t+2);  t >= N-1: F
  row i = n+1:  t <= -2: LEFT(t);  -1 <= t <= 2N-2: oddl(t+2); t >= 2N-1: F
The period-to-period shift relation read off Psi^A (RESULT.md section 2):  Psi^A_{b-1}(i, J) = Psi^A_b(i, J) for i != b-1,
and Psi^A_{b-1}(b-1, J) = Psi^A_b(b, J+1) for J >= b-2, i.e.  X(a+h, J) = X(a, J) off the bar and X(a+h-1, J-1) = X(a, J) on it."""
import sys, os, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np, lib240 as Q
from lib240 import Fform, C

def oddl(n, k): return (2 * k) % (n - 1) - 1
def Flab(n, i, J):
    if i < n: return oddl(n, J - i - 1)
    return (2 * (J if i == n else J - 1)) % (n - 1) - 2
def left(n, t):
    N = (n - 1) // 2; h = n + 2
    if t <= -(N + 5): return 2 * (h + t)
    if t == -(N + 4): return -2
    if t == -(N + 3): return -3
    return oddl(n, t + 2)
def psiA(n, b, flag, i, J):
    """label of the block (i, J) of a period with bar row b."""
    N = (n - 1) // 2; t = J - i
    if t <= -2: return left(n, t)
    if i == n: return oddl(n, t + 2) if t <= N - 2 else Flab(n, i, J)
    if i == n + 1: return oddl(n, t + 2) if t <= 2 * N - 2 else Flab(n, i, J)
    if t <= N - 2:
        if i >= b: return oddl(n, t + 2)
        return -2 if t == -1 else 2 * t
    if t == N - 1: return -2
    if i == n - 1 and flag:
        if t <= 2 * N - 2: return 2 * (t - N)
        if t == 2 * N - 1: return -2
        if t == 2 * N: return -3
        return Flab(n, i, J)
    return -3 if t == N else Flab(n, i, J)
def run(n):
    t0 = time.process_time(); N = (n - 1) // 2; h = n + 2; J1 = 6 * N
    X = Q.xblocks(n, h * (3 * N + 2), J1); r = np.arange(n); byP = {}
    for P in range(2 * N - 1, 3 * N + 1):      # era A is P = 2N .. 3N-1; periods 2N-1 and 3N are controls (range is sharp)
        b = 3 * N + 1 - P
        byP[P] = sum((X[h * P + i, J] != Fform.comb(np.full(n, psiA(n, b, True, i, J)), r, n)).any() for i in range(h) for J in range(J1))
    era = sum(v for P, v in byP.items() if 2 * N <= P <= 3 * N - 1)
    print("n=%d era A periods P = %d..%d (rows %d..%d), %d blocks: X != Psi^A on %d | controls: period %d differs on %d blocks, "
          "period %d on %d | cpu %.1fs maxrss %.0f MB" % (n, 2 * N, 3 * N - 1, h * 2 * N, h * 3 * N - 1, N * h * J1, era,
          2 * N - 1, byP[2 * N - 1], 3 * N, byP[3 * N], time.process_time() - t0, C.mem()), flush=True)
    return era == 0
if __name__ == "__main__":
    for n in map(int, sys.argv[1].split(",")): run(n)
