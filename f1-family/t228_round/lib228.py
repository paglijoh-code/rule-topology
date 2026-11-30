"""lib228.py : T228 helpers (Johnny Paglino, 2026-11-28).
 getwin(n, k0, Ukeep)  : the cert39 window Z (zgen F-continuation, unchanged source) kept from row u = Ukeep (< cert Uk) to Ue.
 codes(...)            : vectorised block codes (bitmask of residues) of combs, of Phi (T223), of F (T32 Fform) and of G (T226).
 labfield              : tiles217.labfield (block code / comb label of the window).
Coordinates as in T223/T226: cell (a, d), u = 2a + d, block (a, J) = d in [nJ, nJ + n), h = n + 2, N = (n - 1)/2."""
import sys, os, types
H = os.path.dirname(os.path.abspath(__file__))
for p in ("../t226_seam", "../t223_lattice", "../t217_tiles", "../t39_F1uniform", "../t32_F1wall"): sys.path.insert(0, os.path.join(H, p))
import numpy as np
import cert39 as c39, Fform, phi223
from tiles217 import labfield, events
ROOT = os.path.abspath(os.path.join(H, "..", ".."))

def rk(n, k):
    N = (n - 1) // 2; c = N * (n + 2)
    return (7 * n * n + 8 * n - 13) // 2 + c * (k - 2) * (k + 7) // 2
def af_rec(n, k0): return rk(n, k0) - (n - 1) // 2 * k0 - 2 * (n + 2)
def k0def(n): return 8 if n == 11 else 6

def certov(n):
    """cert39's own override of zgen's reference row dref at this n (cert_n<n>.txt header; n = 41: 5000, 47: 6000, 53: 7000)."""
    import json, re
    f = os.path.join(H, "..", "t39_F1uniform", "cert_n%d.txt" % n)
    if not os.path.exists(f): return {}
    dref = json.loads(open(f).readline().split("certificate:", 1)[1]).get("dref", 1200)
    return {} if dref == (1200 if n <= 23 else 3000) else {"dref": dref}
VIOL = {}
def getwin(n, k0=None, Ukeep=None, strict=True):
    if k0 is None: k0 = k0def(n)
    D = c39.params(n, k0, **certov(n))
    zs = open(os.path.join(H, "..", "t21_glue", "zgen.py")).read()
    if D["dref"] != 1200:
        for old, new in (("+1200+p+2", "+%d+p+2" % D["dref"]), ("d=1200+((c-1200)%p)", "d=%d+((c-%d)%%p)" % (D["dref"], D["dref"]))):
            assert zs.count(old) == 1; zs = zs.replace(old, new)
    zm = types.ModuleType("zgen"); exec(compile(zs, "zgen.py", "exec"), zm.__dict__)
    if Ukeep is None: Ukeep = D["Uk"]
    G = zm.gen(D["S"], n, D["q"], D["p"], D["a1"], D["ustar"], D["W"], Ukeep, D["Ue"])
    VIOL[n] = G["viol"]
    if strict: assert G["viol"] == 0, ("zgen check-strip violations", n, G["viol"])
    return D, G["Z"], Ukeep

def combcodes(n):
    r = np.arange(n)
    C = {m: int(sum(1 << int(x) for x in r[Fform.comb(m, r, n)])) for m in range(-3, n - 3)}
    return C
def phicode(n, af, A, J):
    """vectorised code of Phi at blocks (A, J) (int arrays, same shape)."""
    N = (n - 1) // 2; h = n + 2; C = combcodes(n)
    v = A - J - af + N - 1; q = v // h; s = v % h
    m = np.full(A.shape, -999, np.int64); kind = np.zeros(A.shape, np.int8)   # 0 C, 1 D, 2 T
    def put(mask, val, k=0):
        sel = mask & (m == -999); m[sel] = val[sel] if isinstance(val, np.ndarray) else val; kind[sel] = k
    ev = s <= N - 1
    conv = J > N - 1 - s - q
    put(ev & conv & (s >= 1), n - 2 - 2 * s); put(ev & conv & (s == 0), -1); put(ev & ~conv, n - 5 - 2 * s)
    put(s == N, -1)
    put((q <= 0) & (s <= 2 * N), 2 * n - 3 - 2 * s); put((q <= 0) & (s == 2 * N + 1), -3); put(q <= 0, -2)
    put(s == N + 1, -3); put(s == 2 * N + 2, -2)
    put((q >= N) & (s == N + 2), -2); put(q >= N, 2 * n - 2 * s)
    x = N + 1 + q
    put((s == N + 2) & (q == 1), -2, 2); put(s == N + 2, -2)
    put(s < x, 2 * n - 2 * s); put(s == x, 2 * n - 3 - 2 * s, 1); put(s <= 2 * N, 2 * n - 3 - 2 * s); put(s >= 0, -3)
    out = np.zeros(A.shape, np.int64)
    for mm, cc in C.items(): out[m == mm] = cc
    sel = kind == 1; out[sel] &= ~(np.int64(1) << (m[sel] + 4))
    sel = kind == 2; out[sel] &= ~(np.int64(1) << (n - 3))
    return out
def Fcode(n, A, J):
    C = combcodes(n); lab = Fform.F_label(A, J, n); out = np.zeros(A.shape, np.int64)
    for mm, cc in C.items(): out[lab == mm] = cc
    return out
def cut(n, k0, A):
    h = n + 2; i = A % h
    return (n - 1) // 2 * k0 + 1 + i - 2 * (i >= n)
def Gcode(n, k0, A, J, af=None):
    if af is None: af = af_rec(n, k0)
    return np.where(J < cut(n, k0, A), phicode(n, af, A, J), Fcode(n, A, J))

def gamcode(n, k, A, J):
    """Gamma_k (T228): the round-k field from a_f(k-1) up to a_f(k).  x = a - a_f(k-1), l = x - (n+1)N.
    Phi_k where J < cut_k and (J <= l or l >= cut_{k-1});  else Phi_{k-1} below the cut c*, F from c*;
    c* = cut_k for i = a mod h < n, cut_{k-1} for i in {n, n+1}  (note cut_k = cut_{k-1} + N)."""
    N = (n - 1) // 2; h = n + 2; i = A % h
    afm, af = af_rec(n, k - 1), af_rec(n, k)
    c1, c2 = cut(n, k - 1, A), cut(n, k, A)
    l = A - afm - (n + 1) * N
    new = (J <= l) | (l >= c1)
    cs = np.where(i < n, c2, c1)
    return np.where(new, np.where(J < c2, phicode(n, af, A, J), Fcode(n, A, J)),
                    np.where(J < cs, phicode(n, afm, A, J), Fcode(n, A, J)))
