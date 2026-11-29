"""era239.py NLIST : an explicit (non-recursive) closed form E of the true table X on the first era of the k = 1 band,
map periods P >= 2 (rows a = P h + i, 0 <= i <= n+1), and the check X == E row by row until the first mismatching row.
Johnny Paglino, 2026-11-28.  Track T239.  [computed] only; no proof.

u = J - i, background B(i, J) = psi235.top(i, J) for i <= n, psi235 sparse row (psi(n+1, J)) for i = n+1.
 rows 0 <= i <= n-1, track: u = N: C(-3);  u = N-1: C(-2);  N-P+1 <= u <= N-2: C(2u);  u = N-P: D(2u-3) = C(2u-3) - {2u+1}.
 bar: rows n+1-P <= i <= n, N+2-P <= J <= n-3-P, depth k = i-(n+1-P), x = n-6-2k, offset (J-(N+2-P)) mod 3 = 0,1,2:
      C(x+1), C(x), C(x+2).
 triangle: n-2-P <= J <= n-4, J+4 <= i <= n: C(2(J-i)+n+2).
 second bar: row i = n-4, J <= N-4: C(5+2J);  J = N-3: C(-1).
 row 0: minus the cells n-2k, 1 <= k <= P, J = 2-k (mod 3), J <= rho_k  (rho_1 = N-4, rho_k = N+1-k for k >= 2).
 row n+1: plus the cells n-1-2k when J = 1-k (mod 3), J <= n-4-k, and n-2-2k when J = 2-k (mod 3), N+1 <= J <= n-3-k,
      for 1 <= k <= P."""
import sys, os, time
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H)
for p in ("../t238_band1", "../t235_corner", "../t32_F1wall"): sys.path.insert(0, os.path.join(H, p))
import numpy as np
import psi235 as P5, corner235 as C
comb = P5.comb
def E(n, P, i, J, opt=()):
    N = (n - 1) // 2; u = J - i
    if i <= n - 1 and u >= N - P - (0 if "t0" in opt else 0):
        if u >= N + 1: return P5.Fb(n, P * (n + 2) + i, J)
        if u == N: return comb(n, -3)
        if u == N - 1: return comb(n, -2)
        if u >= N - P + 1: return comb(n, 2 * u)
        c = comb(n, 2 * u - 3).copy(); c[2 * u + 1] = False; out = c
    elif i <= n: out = P5.top(n, i, J).copy() if i <= n else None
    else: out = P5.psi(n, n + 1, J).copy()
    if i <= n and n + 1 - P <= i and N + 2 - P <= J <= n - 3 - P:
        x = n - 6 - 2 * (i - (n + 1 - P)); out = comb(n, x + (1, 0, 2)[(J - (N + 2 - P)) % 3]).copy()
    if i <= n and n - 2 - P <= J <= n - 4 and i >= J + 4: out = comb(n, 2 * (J - i) + n + 2).copy()
    if i == n - 4 and J <= N - 3: out = comb(n, 5 + 2 * J if J <= N - 4 else -1).copy()
    if i == 0:
        for k in range(1, P + 1):
            rho = N - 4 if k == 1 else N + 1 - k
            if (J - 2 + k) % 3 == 0 and J <= rho and 0 <= n - 2 * k: out[n - 2 * k] = False
    if i == n + 1:
        for k in range(1, P + 1):
            if (J - 1 + k) % 3 == 0 and J <= n - 4 - k: out[n - 1 - 2 * k] = True
            if (J - 2 + k) % 3 == 0 and N + 1 <= J <= n - 3 - k: out[n - 2 - 2 * k] = True
    return out
def run(n, Pmax=None, show=4):
    import view239 as V, Fform
    t = time.process_time(); N = (n - 1) // 2; h = n + 2; JB = 5 * N + 5
    Pmax = Pmax or 2 * N; A = (Pmax + 1) * h
    X = C.xcells(n, A, n * (JB + 2)); r = np.arange(n); first = None; nbad = 0
    for a in range(2 * h, A):
        P, i = divmod(a, h); bad = []
        for J in range(JB):
            e = E(n, P, i, J)
            if (X[a, n * J:n * J + n] != e).any(): bad.append(J)
        if bad:
            nbad += 1
            if first is None: first = (a, P, i)
            if nbad <= show:
                Fv = lambda J: Fform.F(np.full(n, a), n * J + r, n).astype(bool)
                print("  a %d P %d i %d: %s" % (a, P, i, " ".join("J%d(X %s|E %s)" % (J, V.desc(n, X[a, n * J:n * J + n], Fv(J)),
                      V.desc(n, E(n, P, i, J), Fv(J))) for J in bad[:6])))
    print("n=%d: first row with X != E: %s (P1 = N - %s) | rows checked %d..%d | cpu %.1fs maxrss %.0f MB"
          % (n, first, None if first is None else N - first[1], 2 * h, A - 1, time.process_time() - t, C.mem()), flush=True)
if __name__ == "__main__":
    for n in map(int, sys.argv[1].split(",")): run(n)
