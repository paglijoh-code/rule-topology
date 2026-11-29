"""lab44.py : helpers.  True table of F1 in row form R[a][d] = W(a, a+d) (t26 ff.table), block label field
lab[a][J] = m if block (a, J) (residues 1..n-1 of d = nJ + r) is the comb C(m), -3 <= m <= n-4 (C(-3) has n-1 extra;
we use -3 for C(-3) and n-4 for C(n-4)), else 99 (non-comb block)."""
import sys, os, numpy as np
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(H, "..", "t26_farfield")); sys.path.insert(0, os.path.join(H, "..", "t32_F1wall"))
import ff, Fform
def par(n): N = (n-1)//2; h = n+2; return N, h, n*N, N*h
def rk(n, k): N, h, p, c = par(n); return (7*n*n+8*n-13)//2 + c*(k-2)*(k+7)//2
def combs(n):
    r = np.arange(n); tab = {}
    for m in range(-3, n-3):
        key = tuple(np.nonzero(Fform.comb(m, r, n))[0]); tab.setdefault(key, m)
    return tab
def labels(R, n):
    A, D = R.shape; nb = D // n; tab = combs(n)
    lab = np.full((A, nb), 99, np.int16)
    # encode each block as an integer bitmask
    w = (1 << np.arange(n, dtype=np.int64))
    B = R[:, :nb*n].reshape(A, nb, n).astype(np.int64) @ w
    keys = {sum(1 << r for r in k): m for k, m in tab.items()}
    for code, m in keys.items(): lab[B == code] = m
    return lab, B
def table(n, A, D): return ff.table([1, 2, n, n+1], n, A, D)
def gcomb(m, g, r, n):
    """generalised comb: {1 <= r <= m, r = m mod 3} u {r >= m+g, r = m+1 mod 3}; g = 4 is C(m), g = 7 the front blocks."""
    return (r >= 1) & ((((r - m) % 3 == 0) & (r <= m)) | (((r - m - 1) % 3 == 0) & (r >= m + g)))
def labels2(R, n):
    """lab[a][J] = m, gap[a][J] in {4,7} (0 = neither), for blocks given by a gap-4 or gap-7 comb (first match, m from -6..n-1)."""
    A, D = R.shape; nb = D // n; w = (1 << np.arange(n, dtype=np.int64))
    B = np.zeros((A, nb), np.int64)
    for a0 in range(0, A, 512): B[a0:a0+512] = R[a0:a0+512, :nb*n].reshape(-1, nb, n).astype(np.int64) @ w   # chunked (memory)
    lab = np.full((A, nb), 99, np.int16); gap = np.zeros((A, nb), np.int8); r = np.arange(n)
    for g in (4, 7):
        for m in range(-6, n):
            code = int((gcomb(m, g, r, n).astype(np.int64) * w).sum())
            sel = (B == code) & (gap == 0); lab[sel] = m; gap[sel] = g
    return lab, gap, B
