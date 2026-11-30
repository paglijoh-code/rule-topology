"""rightP244.py : T244 check of T241's [argued] right-of-zone step.  lp44 proof, all n = 6M+5, M >= 1, that T241's
Psi_P (base241.psiP) equals F (base241.Fval) on every block 3N+1 <= J <= 5N+6 of every row 0 <= i <= n+1 of every period
2 <= P <= N-2.  With inspection of psiP's clauses (every non-F clause has J <= 3N), this gives Psi_P = F for all J >= 3N+1,
the fact T241's right-of-zone argument uses (cells J >= 3N+4 read only blocks >= 3N+3).  Johnny Paglino, 2026-11-28.  T244."""
import sys, os
H = os.path.dirname(os.path.abspath(__file__))
for p in ("../t241_period", "../t44_F1table"): sys.path.insert(0, os.path.join(H, p))
import lp44, base241 as B
from base241 import L, n_, N_, sub, addc, mul, Fval
lo = int(sys.argv[1]) if len(sys.argv) > 1 else 1      # J >= 3N + lo
ok = True; nc = lv = ce = 0; tot = 0.0
for al in range(6):
    for be in range(3):
        for rho in range(6):
            for pi in range(3):
                i = L(al, A=6); J = L(be, Q=3); r = L(rho, R=6); P = L(pi, T=3)
                cons = [L(-1, M=1), i, sub(addc(n_, 1), i), sub(J, addc(mul(N_, 3), lo)), sub(addc(mul(N_, 5), 6), J),
                        r, sub(addc(n_, -1), r), addc(P, -2), sub(addc(N_, -2), P)]
                prop = lambda o, P=P, i=i, J=J, r=r: B.psiP(o, P, i, J, r) == Fval(o, i, J, r)
                res, fails, dt = lp44.prove(prop, cons, B.NV); tot += dt; nc += 1
                ok &= res in ("OK", "empty"); lv += lp44.STAT["leaves"]; ce += lp44.STAT["cert"]
                if res not in ("OK", "empty"): print("case", al, be, rho, pi, res, [tuple(map(str, w)) for _, w in fails[:2]], flush=True)
print("Psi_P = F on 3N+%d <= J <= 5N+6, 2 <= P <= N-2:" % lo, "ALL OK" if ok else "SOME FAIL", "| cases", nc, "| leaves", lv,
      "certificates", ce, "| %.1fs" % tot, flush=True)
