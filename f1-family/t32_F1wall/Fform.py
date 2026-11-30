"""Closed forms for the far field F of ({1,2,n,n+1}, n), n = 5 (mod 6). Vectorised (numpy int arrays a, d)."""
import numpy as np
def zeta_blk(j, r, n):
    """ζ block j in [1,N], residue r in [0,n): P iff r>=1 and ((r = 2j mod 3 and r <= 2j-3) or (r = 2j+1 mod 3 and r >= 2j+1))."""
    return (r >= 1) & ((((r - 2 * j) % 3 == 0) & (r <= 2 * j - 3)) | (((r - 2 * j - 1) % 3 == 0) & (r >= 2 * j + 1)))
def zetap_blk(i, r, n):
    """ζ' block i in [0,N-1]: P iff r>=1 and ((r = 2i-2 mod 3 and r <= 2i-2) or (r = 2i-1 mod 3 and r >= 2i+2))."""
    return (r >= 1) & ((((r - 2 * i + 2) % 3 == 0) & (r <= 2 * i - 2)) | (((r - 2 * i + 1) % 3 == 0) & (r >= 2 * i + 2)))
def F(a, d, n):
    a = np.asarray(a); d = np.asarray(d); N = (n - 1) // 2; h = n + 2
    i = a % h; J = d // n; r = d % n
    jA = (J - i - 1) % N + 1                      # in [1,N]
    jB = np.where(i == n, J % N, (J - 1) % N)     # in [0,N-1]
    return np.where(i < n, zeta_blk(jA, r, n), zetap_blk(jB, r, n))
def bulk_violations(n):
    """Number of cells in one period block (h x p) where F fails the bulk rule (a,d) reads (a, d-s), (a-s, d+s)."""
    h = n + 2; p = n * (n - 1) // 2
    a = np.arange(h)[:, None] + 5 * h; d = np.arange(p)[None, :] + 5 * p
    bad = np.zeros((h, p), bool)
    for s in (1, 2, n, n + 1): bad |= F(a, d - s, n) | F(a - s, d + s, n)
    return int((F(a, d, n) != ((d % n != 0) & ~bad)).sum())

# ---------------- comb labels ----------------
def comb(m, r, n):
    """C(m), m in [-3, n-4]: gap-3 comb in residues 1..n-1 with one gap of 4 between m and m+4 (vectorised in m, r)."""
    return (r >= 1) & ((((r - m) % 3 == 0) & (r <= m)) | (((r - m - 1) % 3 == 0) & (r >= m + 4)))
def oddl(k, n):  return (2 * k) % (n - 1) - 1          # odd labels -1,1,...,n-4 (period N in k)
def evenl(k, n): return (2 * k) % (n - 1) - 2          # even labels -2,0,...,n-5
def F_label(a, J, n):
    i = a % (n + 2)
    return np.where(i < n, oddl(J - i - 1, n), np.where(i == n, evenl(J, n), evenl(J - 1, n)))
def PR_label(K, n):
    K = K % (n + 2)
    return np.where(K < n, oddl(K, n), np.where(K == n, -2, -3))
def PL_label(K, n):
    N = (n - 1) // 2; K = K % (n + 2)
    return np.where(K <= N, evenl(K, n), np.where(K == N + 1, -3, oddl(K - N - 2, n)))
def field(lab, n):
    """field (a,d) -> bool from a label function lab(a, J)."""
    return lambda a, d: comb(lab(a, d // n), d % n, n)
def PR(a, d, n, kap=0): return comb(PR_label(d // n - a - kap, n), d % n, n)
def PL(a, d, n, kap=0): return comb(PL_label(d // n - a - kap, n), d % n, n)
def viol(P, n, A, D):
    """bulk-rule violations of field P(a,d) on the block [5A,6A) x [5D,6D) (a,d coordinates)."""
    a = np.arange(A)[:, None] + 5 * A; d = np.arange(D)[None, :] + 5 * D
    bad = np.zeros((A, D), bool)
    for s in (1, 2, n, n + 1): bad |= P(a, d - s) | P(a - s, d + s)
    return int((P(a, d) != ((d % n != 0) & ~bad)).sum())
