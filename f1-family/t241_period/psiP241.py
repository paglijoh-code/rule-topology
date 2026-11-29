"""psiP241.py NLIST [PMAX] : the explicit closed form Psi_P of the true table X of F1 = ({1,2,n,n+1}, n), n = 6M+5, on
era 1 of the k = 1 band, with the map period P as a parameter, and the block-by-block check X == Psi_P on every row
a = P h + i, 2 <= P <= PMAX (default N-2), 0 <= i <= n+1, blocks J < 5N+5.  Johnny Paglino, 2026-11-28.  Track T241.

N = (n-1)/2, h = n+2, C(m) = Fform.comb, top / sparse / F = T235's rows 0..n, row n+1 and F (psi235), G = psi235.G,
u = J - i.  Psi_P(i, J), in order of precedence:
 1 track (rows i <= n-1, u >= N-P):  u >= N+1: F;  u = N: C(-3);  u = N-1: C(-2);  N-P+1 <= u <= N-2: C(2u);
        u = N-P: C(2u-3) minus {2u+1}.
 rows 0 <= i <= n off the track: start from top(i, J), label g0 = G(i); then
 2 copies:  row i = n-4-6j (j >= 0) once P >= 2+3j:  J <= N-4-3j: C(G(i)+3+2J);  J = N-3-3j: C(-1);  there g0 = G(i)+3.
 3 bar:  rows i >= n+1-P (depth k = i-(n+1-P), x = n-6-2k), N+2-P <= J <= n-3-P, where g0 + 2J > x + 2:
        C(x+1), C(x), C(x+2) for (J-(N+2-P)) mod 3 = 0, 1, 2.
 4 triangle:  n-2-P <= J <= n-4, i >= J+4:  C(2(J-i)+n+2).
 5 row n+1:  sparse(J) plus, for 1 <= k <= P, the cell n-1-2k when J = 1-k (mod 3), J <= n-4-k, and the cell n-2-2k
        when J = 2-k (mod 3), N+3-k <= J <= n-3-k.
 6 row 0 (also on the track):  minus, for 1 <= k <= P, the cell n-2k when J = 2-k (mod 3) and J <= N-4 (k = 1),
        J <= N+1-k (k >= 2).
X == Psi_P on 2 <= P <= N-2 [computed n=11..89]; the first failure is row n+1 of period N-1 (the era end).
Theorem E1 (base241.py) proves it for all n."""
import sys, os, time
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H)
for p in ("../t239_band", "../t238_band1", "../t235_corner", "../t32_F1wall", "../t228_round", "../t230_base"):
    sys.path.insert(0, os.path.join(H, p))
import numpy as np
import psi235 as P5, corner235 as C
comb = P5.comb
OPT = set()
def G(n, i): return P5.G(n, i)
def psiP(n, P, i, J):
    N = (n - 1) // 2; u = J - i; rr = np.arange(n)
    out = None
    if i <= n - 1 and u >= N - P:                                      # track
        if u >= N + 1: return P5.Fb(n, i, J)
        if u == N: out = comb(n, -3)
        elif u == N - 1: out = comb(n, -2)
        elif u >= N - P + 1: out = comb(n, 2 * u)
        else: out = comb(n, 2 * u - 3).copy(); out[2 * u + 1] = False
        track = True
    else: track = False
    if not track:
        if i <= n:
            out = P5.top(n, i, J).copy(); g0 = G(n, i)
            for j in range(0, n):                                      # copies of the second bar
                if i == n - 4 - 6 * j and P >= 2 + 3 * j:
                    if J <= N - 4 - 3 * j: out = comb(n, G(n, i) + 3 + 2 * J).copy(); g0 += 3
                    elif J == N - 3 - 3 * j: out = comb(n, -1).copy(); g0 += 3
            x = n - 6 - 2 * (i - (n + 1 - P))
            if n + 1 - P <= i and N + 2 - P <= J <= n - 3 - P and g0 + 2 * J > x + 2:
                out = comb(n, x + (1, 0, 2)[(J - (N + 2 - P)) % 3]).copy()
            if n - 2 - P <= J <= n - 4 and i >= J + 4: out = comb(n, 2 * (J - i) + n + 2).copy()
        else:
            out = P5.psi(n, n + 1, J).copy()
            for k in range(1, P + 1):
                if (J - 1 + k) % 3 == 0 and J <= n - 4 - k: out[n - 1 - 2 * k] = True
                if (J - 2 + k) % 3 == 0 and N + 3 - k <= J <= n - 3 - k: out[n - 2 - 2 * k] = True
    if i == 0:
        for k in range(1, P + 1):
            rho = N - 4 if k == 1 else N + 1 - k
            if (J - 2 + k) % 3 == 0 and J <= rho and 0 <= n - 2 * k: out[n - 2 * k] = False
    return out
def front(n, i): return P5.front(n, i)
def run(n, P0=2, P1=None, show=3, JB=None):
    import view239 as V, Fform
    t = time.process_time(); N = (n - 1) // 2; h = n + 2; JB = JB or 5 * N + 5; P1 = P1 or N
    X = C.xcells(n, (P1 + 1) * h, n * (JB + 2)); r = np.arange(n); first = None; nbad = 0
    for P in range(P0, P1 + 1):
        for i in range(h):
            a = P * h + i; bad = [J for J in range(JB) if (X[a, n * J:n * J + n] != psiP(n, P, i, J)).any()]
            if bad:
                nbad += 1
                if first is None: first = (P, i)
                if nbad <= show:
                    Fv = lambda J: Fform.F(np.full(n, a), n * J + r, n).astype(bool)
                    print("  P %d i %d: %s" % (P, i, " ".join("J%d(X %s|Y %s)" % (J, V.desc(n, X[a, n*J:n*J+n], Fv(J)),
                          V.desc(n, psiP(n, P, i, J), Fv(J))) for J in bad[:8])))
    print("n=%d P %d..%d: bad rows %d, first %s | cpu %.1fs maxrss %.0f MB" % (n, P0, P1, nbad, first, time.process_time() - t, C.mem()), flush=True)
    return first
if __name__ == "__main__":
    for n in map(int, sys.argv[1].split(",")): run(n, P1=int(sys.argv[2]) if len(sys.argv) > 2 else None)
