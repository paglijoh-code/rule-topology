#!/usr/bin/env python3
"""T273 (referee of T272), item 3: test Theorem T272's bounds on certified Z1 walls.
Run from repo root: nice .venv/bin/python -I m11/t273_ref272/bounds273.py KEY NWIN
KEY = a T31 key (m11/t31_GRall/found/KEY.json, certificate parameters as certified by cert.py), NWIN = windows to cover.
Builds the true table X to u* (full width), then the F-continuation Z (zgen.py's construction, Lemma G slab, held
columns at F, check strip counted) streamed to Uend with a width W sized for the edge; nothing but e(u) and the
per-row last defect d*(a) is kept. Then:
  e(u) = max{d : X(u,d) != F(u,d), a = (u-d)/2 >= a1}; ebar = running max
  pre(a) = d*(a) + 1 (T86 Lemma 1), M1(a) = running max over a1..a   (independent of BRIDGE A.2; A.2(2) is checked)
  skeleton from cert.py: eps_j, U_j = eps_j - h_e, H_j = H_0 + jB with H_0 = max e on window 0
  checks: window maxima = H_j (G-R part 2); D_pre; rho_j, k(a); R2 window; eta_j; mu_j against T272 (b), (c)."""
import sys, json, math, numpy as np
from fractions import Fraction as Fr
key = sys.argv[1]; NWIN = int(sys.argv[2])
C = json.load(open("m11/t31_GRall/found/%s.json" % key))["C"]
S = C["S"]; n = C["n"]; q = C["q"]; p = C["p"]; a1 = C["a1"]; ustar = C["ustar"]; m = max(S)
(to, so), (ti, si) = C["so"], C["si"]; Ko, Ki = C["Ko"], C["Ki"]; T0 = C["T0"]; b0 = C["beta0"]; he = C["he"]
vo = Fr(so, to); vi = Fr(si, ti); B = Ko * so; Th = Ko * to + Ki * ti; assert Ko * so == Ki * si
b1 = b0 + T0; e0 = (vo * b0 + vi * b1) / (vo + vi); E0 = vo * (e0 - b0); L0 = T0 + Ko * to
eps = lambda j: e0 + j * L0 + Fr(j * (j - 1), 2) * Th
U = [eps(j) - he for j in range(NWIN + 2)]; Uend = math.ceil(U[NWIN + 1]) + 10
W = int(1.25 * math.sqrt(float(2 * B * B) / Th * Uend)) + 6 * m + 2 * B + 200
print("wall", key, "S", S, "n", n, "q", q, "p", p, "| B", B, "Theta", Th, "L0", L0, "T0", T0, "| U_0 = %.2f, Uend %d, W %d" % (float(U[0]), Uend, W))
# ---- true table to u*, full width (as zgen.py)
Wx = ustar + 2 * m + 2; dd = np.arange(Wx); X = np.zeros((ustar + 1, Wx), bool)
for u in range(ustar + 1):
    bad = np.zeros(Wx, bool)
    for s in S:
        if u - s < 0: continue
        pr = X[u - s]; bad[:Wx - s] |= pr[s:]; bad[s:] |= pr[:Wx - s]; bad[:s] |= pr[s:0:-1][:s]
    X[u] = ((dd - u) % 2 == 0) & (dd % n != 0) & (dd <= u) & ~bad
Bq = np.zeros((q, p), bool)
for r in range(q):
    a = 1000 + ((r - 1000) % q)
    for c in range(p):
        d = 1200 + ((c - 1200) % p); Bq[r, c] = X[2 * a + d, d]
def Ff(u, d):
    d = np.asarray(d); ok = ((d - u) % 2 == 0) & (d % n != 0)
    return Bq[((u - d) // 2) % q, d % p] & ok
e = np.full(Uend + 1, -1, np.int64); dstar = np.full(Uend // 2 + 2, -1, np.int64)
for u in range(2 * a1, ustar + 1):
    dmax = u - 2 * a1; df = np.nonzero(X[u, :dmax + 1] != Ff(u, dd[:dmax + 1]))[0]
    if len(df):
        e[u] = df[-1]; a = (u - df) // 2; np.maximum.at(dstar, a, df)
# ---- Lemma G slab and streamed continuation of width W
dw = np.arange(W); buf = {}
for u in range(ustar - m + 1, ustar + 1):
    full = Ff(u, dw).copy(); lim = min(W, Wx)
    sel = (u - dw[:lim]) // 2 >= a1 - m; full[:lim] = np.where(sel, X[u, :lim], full[:lim])
    assert (full[W - 2 * m:] == Ff(u, dw)[W - 2 * m:]).all(); buf[u] = full
del X
viol = 0
for u in range(ustar + 1, Uend + 1):
    bad = np.zeros(W, bool)
    for s in S:
        pr = buf[u - s]; bad[:W - s] |= pr[s:]; bad[s:] |= pr[:W - s]; bad[:s] |= pr[s:0:-1][:s]
    row = ((dw - u) % 2 == 0) & (dw % n != 0) & ~bad; f = Ff(u, dw)
    viol += int((row[W - 2 * m:W - m] != f[W - 2 * m:W - m]).sum()); row[W - m:] = f[W - m:]
    df = np.nonzero(row != f)[0]; df = df[df <= u - 2 * a1]
    if len(df):
        e[u] = df[-1]; a = (u - df) // 2; np.maximum.at(dstar, a, df)
    buf[u] = row; del buf[u - m]
print("held-column check-strip violations:", viol, "| max e over run:", int(e.max()), "< W - 6m - B =", W - 6 * m - B, int(e.max()) < W - 6 * m - B)
eb = np.maximum.accumulate(e)
# ---- windows (G-R part 2)
cu = [math.ceil(x) for x in U]
H0 = int(e[cu[0]:cu[1]].max()); Dpre = max(0, int(e[:cu[0]].max()) - H0)
wm = [int(e[cu[j]:cu[j + 1]].max()) for j in range(NWIN + 1)]
dev = [wm[j] - (H0 + j * B) for j in range(NWIN + 1)]
print("H_0 = %d (E_0 = %.2f, c_0 = %.2f) | max e on u < U_0: %d -> D_pre = %d" % (H0, float(E0), H0 - float(E0), int(e[:cu[0]].max()), Dpre))
print("G-R part 2: window max - (H_0 + jB), j = 0..%d: %s" % (NWIN, "all 0" if not any(dev) else str(dev)))
# ---- rows: M1 from per-row last defects (rows complete: 2a + W <= Uend)
amax = (Uend - W) // 2
pre = dstar[:amax + 1] + 1; M1 = np.zeros(amax + 1, np.int64); M1[a1:] = np.maximum.accumulate(pre[a1:])
A = np.arange(a1, amax + 1); phi = 2 * A + M1[a1:] - 1
okA2 = bool((M1[a1:] == 1 + eb[np.minimum(phi, Uend)]).all())
print("BRIDGE A.2(2) M1(a) = 1 + ebar(2a + M1(a) - 1) on a = %d..%d: %s" % (a1, amax, okA2))
J = [j for j in range(NWIN + 1) if phi[-1] >= U[j]]
rho = [int(A[np.argmax(phi >= U[j])]) for j in J]
print("rho_j:", len(rho), "round starts; strictly increasing:", all(x < y for x, y in zip(rho, rho[1:])))
k = np.searchsorted(np.array(rho), A, side="right") - 1; sel = k >= 0
xi = M1[a1:][sel] - (B * k[sel] + H0 + 1)
sel1 = k >= 1; xi1 = M1[a1:][sel1] - (B * k[sel1] + H0 + 1)
print("R2: M1 - (Bk + H_0 + 1) on a >= rho_0: [%d, %d]; on a >= rho_1: [%d, %d]; claimed window [1 - B, 1 + D_pre]... read as [%d, %d]"
      % (xi.min(), xi.max(), xi1.min(), xi1.max(), -B, Dpre))
print("   (T272 (b) states Bk + H_0 + 1 - B <= M1 <= Bk + H_0 + 1 + D_pre, i.e. xi in [-B, D_pre])  holds on a >= rho_1:",
      bool(xi1.min() >= -B and xi1.max() <= Dpre), "| on a >= rho_0:", bool(xi.min() >= -B and xi.max() <= Dpre))
eta = [2 * rho[j] - U[j] + B * j + H0 for j in range(len(rho))]
print("eta_j = 2 rho_j - U_j + Bj + H_0: min %.2f max %.2f width %.2f (claimed interval width <= 2B + 2 + D_pre = %d)"
      % (float(min(eta)), float(max(eta)), float(max(eta) - min(eta)), 2 * B + 2 + Dpre))
lam = Fr(Th, 2); mub = Fr(L0 - B, 2)
mu = [rho[j + 1] - rho[j] - lam * j for j in range(len(rho) - 1)]
print("lambda = Theta/2 = %s; mu_bar = (L0 - B)/2 = %s; mu_j range [%s, %s]; max |mu_j - mu_bar| = %s (claimed <= B + 1 + D_pre/2 = %s)"
      % (lam, mub, min(mu), max(mu), max(abs(x - mub) for x in mu), B + 1 + Fr(Dpre, 2)))
print("mu_j values:", sorted(set(int(x) for x in mu)), "| last 10 mu_j:", [int(x) for x in mu[-10:]])
d2 = sorted(set(int((rho[j + 2] - rho[j + 1]) - (rho[j + 1] - rho[j])) for j in range(len(rho) - 2)))
print("second differences of rho_j:", d2)
