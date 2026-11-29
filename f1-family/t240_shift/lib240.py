"""lib240.py : shared helpers for T240 (shift / transfer route).  Johnny Paglino, 2026-11-28.
X = true table of F1 = ({1,2,n,n+1}, n), cellwise (corner235.xcells).  Block (a, J): cells d = nJ + r."""
import sys, os
H = os.path.dirname(os.path.abspath(__file__))
for p in ("../t235_corner", "../t228_round", "../t230_base", "../t32_F1wall"): sys.path.insert(0, os.path.join(H, p))
import numpy as np, Fform
import corner235 as C
import lib228 as L

def consts(n):
    N = (n - 1) // 2; h = n + 2
    return dict(N=N, h=h, m=n + 1, p=n * N, af1=L.af_rec(n, 1), af0=L.af_rec(n, 0), af2=L.af_rec(n, 2))
def xblocks(n, Amax, Jmax):
    """X as bool [a, J, r]."""
    return C.xcells(n, Amax, n * Jmax).reshape(Amax, Jmax, n)
def Fblocks(n, Amax, Jmax):
    a = np.arange(Amax)[:, None] + 0 * np.arange(n * Jmax)[None, :]; d = 0 * a + np.arange(n * Jmax)[None, :]
    return Fform.F(a, d, n).astype(bool).reshape(Amax, Jmax, n)
def comblabel(n, B):
    """label m in [-3, n-4] with block == C(m), else -9.  B bool [..., n]."""
    out = np.full(B.shape[:-1], -9, np.int64); r = np.arange(n)
    for m in range(-3, n - 3):
        c = Fform.comb(np.full(n, m), r, n)
        out[(B == c).all(-1)] = m
    return out
