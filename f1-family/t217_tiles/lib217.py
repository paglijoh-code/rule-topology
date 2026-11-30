"""lib217.py: build the F1 window Z (t39 cert39.params + t21 zgen, unchanged sources), block labels, closed-form label fields.
Coordinates: u=2a+d, cell (a,d); block (a,J) = d in [nJ,nJ+n), residue r = d-nJ. Z[u-Uk,d]."""
import sys, os, types, numpy as np
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(H, "..", "t39_F1uniform")); sys.path.insert(0, os.path.join(H, "..", "t32_F1wall"))
import cert39 as c39
import Fform
def getZ(n, k0=None, **ov):
    if k0 is None: k0 = 8 if n == 11 else 6
    D = c39.params(n, k0, **ov)
    zs = open(os.path.join(H, "..", "t21_glue", "zgen.py")).read()
    if D["dref"] != 1200:
        for old, new in (("+1200+p+2", "+%d+p+2" % D["dref"]), ("d=1200+((c-1200)%p)", "d=%d+((c-%d)%%p)" % (D["dref"], D["dref"]))):
            zs = zs.replace(old, new)
    zm = types.ModuleType("zgen"); exec(compile(zs, "zgen.py", "exec"), zm.__dict__)
    S = D["S"]
    G = zm.gen(S, n, D["q"], D["p"], D["a1"], D["ustar"], D["W"], D["Uk"], D["Ue"])
    return D, G
def combs(n):
    """matrix CM[m+3, r] bool, m in -3..n-4"""
    r = np.arange(n)[None, :]; m = np.arange(-3, n - 3)[:, None]
    return Fform.comb(m, r, n)
def labels(Z, Uk, n, arange, Jmax):
    """label array Lab[a-a0, J] : comb label m, or -99 (not a comb). Blocks fully inside Z only, else -98."""
    CM = combs(n); W = Z.shape[1]
    a0, a1 = arange; out = np.full((a1 - a0, Jmax), -98, np.int32)
    code = (CM * (1 << np.arange(n, dtype=object)[None, :])).sum(1) if False else None
    key = {tuple(np.nonzero(CM[i])[0]): i - 3 for i in range(CM.shape[0])}
    r = np.arange(n)
    for ia, a in enumerate(range(a0, a1)):
        for J in range(Jmax):
            d0 = n * J
            if d0 + n > W: break
            u = 2 * a + d0 + r
            if u[0] < Uk or u[-1] - Uk >= Z.shape[0]: continue
            bits = Z[u - Uk, d0 + r]
            out[ia, J] = key.get(tuple(np.nonzero(bits)[0]), -99)
    return out
