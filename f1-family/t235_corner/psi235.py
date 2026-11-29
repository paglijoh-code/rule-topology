"""psi235.py NLIST : a closed form Psi of the true table X on the corner rows 0 <= a <= 2n+1 (= rows a < 2m), all d >= 0, and
the check X == Psi on rows a < 2m, d < 4p + 3n.  Johnny Paglino, 2026-11-28.  Track T235.

Blocks (a, J), d = nJ + r.  C(m) = Fform.comb (gap-4 comb), N = (n-1)/2, h = n+2.  For 0 <= a <= n:
  G(a) = n - a + c(a mod 3), c = (-1, -2, 0) for a mod 3 = (0, 1, 2), when a <= n-1;  G(n) = -3;
  front f(a) = a + 1 (a <= n-1), f(n) = n - 1.
  Psi(a, J) = F(a, J)                      for J >= f(a);
            = C(G(a) + 2J)                 for J < f(a) and G(a) + 2J <= n - 4               ("left" part);
            = C(-3), C(-2), C(-1), C(n-4)  for J < f(a), G(a) + 2J > n-4, by t = a - J: t = 0, t = 1, 2 (mod 3), t = 0 (mod 3) t >= 3
                                                                                              ("diagonal" part).
Row a = n+1 (the sparse row): J = 0: empty; 1 <= J <= N: {2J-1}, plus {n-1} if J = 1 (mod 3);
  N+1 <= J <= n-1: with mu = 2J - n, {1 <= r <= mu, r = mu (mod 3)} u {r >= max(n-2, mu+4), r = mu+1 (mod 3)};  J >= n: F.
Rows a = h + a', 0 <= a' <= n-1: Psi(a, J) = Psi(a', J) (with F(a', J) = F(a, J), period h), except the track
  J = a - N - 4: T = C(-2) minus {n-3};   J = a - N - 3: C(-3);
  and, on row a = n+2 only, the blocks J = 1 (mod 3), 1 <= J <= N-4, lose the cell r = n-2.
Consequences read off Psi (by hand, section 2 of RESULT.md): (CF) and (BASE) of T234."""
import sys, os, time, resource
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H); sys.path.insert(0, os.path.join(H, "../t32_F1wall"))
import numpy as np, Fform
import corner235 as C

def G(n, a):
    if a == n: return -3
    return n - a + (-1, -2, 0)[a % 3]
def front(n, a): return a + 1 if a <= n - 1 else n - 1
def comb(n, m): r = np.arange(n); return Fform.comb(np.full(n, m), r, n)
def Fb(n, a, J): return Fform.F(np.full(n, a), n * J + np.arange(n), n).astype(bool)
def top(n, a, J):                                     # rows 0..n
    if J >= front(n, a): return Fb(n, a, J)
    g = G(n, a) + 2 * J
    if g <= n - 4: return comb(n, g)
    t = a - J
    if t == 0: return comb(n, -3)
    return comb(n, (None, -2, -1)[t % 3]) if t % 3 else comb(n, n - 4)
def psi(n, a, J):
    N = (n - 1) // 2; h = n + 2; r = np.arange(n)
    if a <= n: return top(n, a, J)
    if a == n + 1:
        if J == 0: return np.zeros(n, bool)
        if J <= N: return (r == 2 * J - 1) | ((r == n - 1) & (J % 3 == 1))
        if J <= n - 1:
            mu = 2 * J - n
            return ((r >= 1) & (r <= mu) & ((r - mu) % 3 == 0)) | ((r >= n - 2) & (r >= mu + 4) & ((r - mu - 1) % 3 == 0))
        return Fb(n, a, J)
    assert a <= 2 * n + 1
    if J == a - N - 4: c = comb(n, -2); c[n - 3] = False; return c
    if J == a - N - 3: return comb(n, -3)
    c = top(n, a - h, J)
    if a == n + 2 and J % 3 == 1 and 1 <= J <= N - 4: c = c.copy(); c[n - 2] = False
    return c
def run(n):
    t = time.process_time(); N = (n - 1) // 2; p = n * N; Dt = 4 * p + 3 * n; A = 2 * n + 2
    X = C.xcells(n, A, Dt); bad = []
    for a in range(A):
        for J in range(Dt // n):
            if (X[a, n * J:n * J + n] != psi(n, a, J)).any(): bad.append((a, J))
    print("n=%d rows a < 2m, blocks J < %d: X != Psi on %d blocks %s | cpu %.1fs maxrss %.0f MB"
          % (n, Dt // n, len(bad), bad[:12], time.process_time() - t, C.mem()), flush=True)
    return not bad
if __name__ == "__main__":
    for n in map(int, sys.argv[1].split(",")): run(n)
