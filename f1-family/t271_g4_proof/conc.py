"""conc.py : concrete checks of the T262 row form with a free integer t1.
 conc.py rule NMIN NMAX : for each n = 3 mod 6, the t1 values (0 <= t1 < q) for which the doubly periodic F satisfies the G4 bulk rule
 F(a,d) = [n | d is false] and no s in {2,3,4,n,n+2} with F(a,d-s) or F(a-s,d+s)."""
import sys, numpy as np
def F(a, d, n, t1, c=0):
    q = n + 4; p = n * (n + 1) // 2; a = np.asarray(a); d = np.asarray(d); i = a % q
    t = np.where(i % 2 == 1, (i - 1) // 2, (i - 1 + q) // 2)
    u = t - t1
    delta = np.where(u < 0, 0, np.where(u < 2, 2 * n + 2, 3 * n))
    e = n + 9 + n * t - delta - c * n
    x = (d - e) % p; k = np.minimum(x // q, (n - 5) // 2); y = x - k * q
    L = np.where(k == (n - 5) // 2, q + 6, q)
    return (d % n != 0) & (y % 6 <= 1) & (y < L - 1)
def block(n, t1, c=0):
    q = n + 4; p = n * (n + 1) // 2
    return F(np.arange(q)[:, None], np.arange(p)[None, :], n, t1, c)
def rule_bad(P, n):
    q, p = P.shape; S = (2, 3, 4, n, n + 2); d = np.arange(p); bad = np.zeros_like(P)
    for s in S:
        bad |= np.roll(P, s, axis=1)                       # P(a, d-s)
        bad |= np.roll(np.roll(P, s, axis=0), -s, axis=1)  # P(a-s, d+s)
    want = (d % n != 0)[None, :] & ~bad
    return int((want != P).sum())
if __name__ == "__main__":
    lo, hi = int(sys.argv[2]), int(sys.argv[3])
    for n in range(lo, hi + 1, 6):
        q = n + 4
        ok = [t1 for t1 in range(-2, q + 2) if rule_bad(block(n, t1), n) == 0]
        print("n", n, "q", q, "t1 satisfying bulk rule:", ok, flush=True)
