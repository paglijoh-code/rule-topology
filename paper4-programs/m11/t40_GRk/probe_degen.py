"""probe_degen.py : the R8_k test against a DEGENERATE input (track T40 of M11; analogue of
m11/t21_glue/review_probe/probe3.py, which is read, not edited or run). Game S1 = {1,2}, n = 3 is bounded: its table
is doubly periodic away from a start-up band, so every translation condition of a k-trip atlas can be met by a fake
atlas with B > 0. The fake certificate below has k = 2 with two tents of different lengths. Theorem G-R_k must not
certify it: the expected outcome is that every condition passes except R8_k (and nothing else stops it).
Run from the repo root:  nice .venv/bin/python -I m11/t40_GRk/probe_degen.py
Author: Johnny Paglino."""
import sys, math, numpy as np
sys.path.insert(0, "m11/t40_GRk")
import certk
S = [1, 2]; n = 3; M = max(S); U1 = 3400; W0 = U1 + 2 * M + 2; dd = np.arange(W0); X = np.zeros((U1 + 1, W0), bool)
for u in range(U1 + 1):
    bad = np.zeros(W0, bool)
    for s in S:
        if u - s < 0: continue
        pr = X[u - s]; bad[:W0 - s] |= pr[s:]; bad[s:] |= pr[:W0 - s]; bad[:s] |= pr[s:0:-1][:s]
    X[u] = ((dd - u) % 2 == 0) & (dd % n != 0) & (dd <= u) & ~bad
R = lambda a, d: X[2 * a + d, d]
d = np.arange(1200, 1260); a = np.arange(1000, 1010)
p = next(k for k in range(1, 40) if all((R(aa, d) == R(aa, d + k)).all() for aa in a))
q = next(k for k in range(1, 40) if all((R(aa, d) == R(aa + k, d)).all() for aa in a))
pre = []
for aa in range(312, 1000):
    row = R(aa, np.arange(0, 700)); tail = R(aa, 1200 + ((np.arange(0, 700) - 1200) % p)); nz = np.nonzero(row != tail)[0]; pre.append(int(nz[-1]) + 1 if len(nz) else 0)
print("game", S, n, "| fitted q", q, "p", p, "| max row preperiod over a in [312,1000):", max(pre), "(first 300 rows max %d, last 300 rows max %d: bounded)" % (max(pre[:300]), max(pre[-300:])))
Hh = max(pre); PA = 2 * q; PD = p * PA // math.gcd(p, PA); L = PA * PD // math.gcd(PA, PD); L = L if L % 2 == 0 else 2 * L; L = L * n // math.gcd(L, n)
om = Hh + 4 * M + 2; r = 2 * (om + M) + 2; h = max(r + M, 4 * om); w = h // 2 + om + 1
A = 4 * (2 * w + 2 * M) + 4 * L + 2 * h; A += (-A) % (4 * L)          # length of tent 0; tent 1 is 2L longer; tent 2 = tent 0 + theta_0 = A + 4L
B = L; W = A // 4 + 2 * L + om + 8 * M + 60 + B; ustar = max(3300, W + 2); Uk = ustar + 1
b0 = Uk + h + 2 * L + M + 50; b0 += (-b0) % 2
beta = [b0, b0 + A, b0 + 2 * A + 2 * L]
for trips in (2,):
    C = dict(S=S, n=n, q=q, p=p, a1=312, ustar=ustar, W=W, Uk=Uk, Ue=beta[2] + A + 4 * L + h + 4 * L + 60, k=2, beta=beta,
             so=[[2 * L, L]] * 2, si=[[2 * L, L]] * 2, B=B, tauB=[PA, PA], tauE=[PA, PA], PA=PA, PD=PD, om=om, rb=r, re=r, hb=h, he=h, wb=w, we=w)
    print("degenerate k = 2 certificate:", C)
    ok, fails, info = certk.check(C, pred=False)
    print("PROBE RESULT: %s | failing conditions: %s" % ("CERTIFIED (BAD: the theorem's hypotheses do not exclude a bounded game)" if ok else "not certified", fails))
    print("PROBE VERDICT:", "R8_k is the only failing condition: it is what excludes the bounded game" if (not ok and all(f.startswith("R8_k") for f in fails)) else "see the list above")
