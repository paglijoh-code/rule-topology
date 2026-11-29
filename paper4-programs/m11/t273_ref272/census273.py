#!/usr/bin/env python3
"""T273 item 3: compare T272's predicted row-clock round starts rho_j (from the certificate skeleton and eta_j measured
in bounds273.py) with the census round starts (verify272's clustering, GAP = 40) on the census pre file.
Run: nice .venv/bin/python -I m11/t273_ref272/census273.py PREFILE U0 L0 THETA B H0 ETA"""
import sys, numpy as np
pf = sys.argv[1]; U0, L0, Th, B, H0, eta = map(int, sys.argv[2:8])
pre = np.fromfile(pf, dtype=np.int32).astype(np.int64); M = np.maximum.accumulate(pre)
idx = np.nonzero(np.diff(M))[0] + 1; cl = [[idx[0]]]
for i, g in zip(idx[1:], np.diff(idx)):
    (cl.append([i]) if g > 40 else cl[-1].append(i))
T = np.array([c[0] for c in cl])
rho = []; j = 0
while True:
    Uj = U0 + j * L0 + Th * j * (j - 1) // 2; r = (Uj - B * j - H0 + eta) // 2
    if r >= len(pre): break
    rho.append(r); j += 1
hit = [int(r in set(T.tolist())) for r in rho]
print("census rows", len(pre), "| predicted rho_j in range:", len(rho), "| equal to a census round start:", sum(hit), "of", len(rho))
off = [int(T[np.argmin(abs(T - r))] - r) for r in rho]; print("offset census - predicted:", sorted(set(off)))
ln = np.diff(T[-30:]); print("census last round lengths second differences:", sorted(set(np.diff(ln).tolist())))
print("M(a) - M1(a)-type check at predicted rho_j: M(rho_j) =", [int(M[r]) for r in rho[:3]], "... predicted Bj + H_0 + 1 =", [B * j + H0 + 1 for j in range(3)])
