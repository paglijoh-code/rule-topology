"""audit270.py : referee audit of T268's lp44 runs.  Johnny Paglino, 2026-11-28.  Track T270.
Wraps lp44.mod3 (as bound inside lat223 and round228) to record every form whose residue mod 3 is taken during Theorem W,
Lemma S (K1 = 2) and Lemma P, and prints the number of calls and the set of unknown-coefficient vectors (all must be multiples
of 3; lp44.mod3 asserts it).  Then runs extra mutants: W with K1 = 1 (round 1 included), W with q up to Lam+3N (one past the
proved range), W with q >= -1."""
import sys, os, time
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(H, "../t268_W"))
import w268 as W, lp44, lat223, round228 as R
calls = [0]; vecs = set(); orig = lp44.mod3
def m3(Lf):
    calls[0] += 1; vecs.add(tuple(Lf[1:])); return orig(Lf)
lat223.mod3 = m3; R.mod3 = m3
ok, leaves, certs, tot, bad = W.run(quiet=True); print("W: ok", ok, "leaves", leaves, "certs", certs, "| mod3 calls", calls[0], "coef vectors", sorted(vecs))
c0 = calls[0]; vecs.clear(); R.K1[0] = 2
ok2, l2, c2, t2, b2 = R.run("slack", quiet=True); print("S: ok", ok2, "leaves", l2, "| mod3 calls", calls[0] - c0, "coef vectors", sorted(vecs))
c0 = calls[0]; vecs.clear()
ok3, l3, c3, t3, b3 = W.run_period(quiet=True); print("P: ok", ok3, "leaves", l3, "| mod3 calls", calls[0] - c0, "coef vectors", sorted(vecs))
print("all coefficient entries multiples of 3:", all(v % 3 == 0 for vv in vecs for v in vv))
# extra mutants / boundary probes
W.K1[0] = 1; ok, *_r, bad = W.run(quiet=True, stop_first=True, budget=60); print("probe K1=1 (Lam >= 1):", "holds" if ok else "fails %s" % (bad[0],))
W.K1[0] = 2
from lp44 import sub, add, addc, mul
oldc = W.wcons
def wide(hi, off, iota):
    c = oldc(hi, off, iota); q = W.L(q=1); c[3] = sub(add(W.LAM, addc(mul(W.N_, 3), 0)), q); return c
W.wcons = wide; ok, *_r, bad = W.run(quiet=True, stop_first=True, budget=60); print("probe q <= Lam+3N:", "holds" if ok else "fails %s" % (bad[0],))
def lowq(hi, off, iota):
    c = oldc(hi, off, iota); c[2] = addc(W.L(q=1), 1); return c
W.wcons = lowq; ok, *_r, bad = W.run(quiet=True, stop_first=True, budget=60); print("probe q >= -1:", "holds" if ok else "fails %s" % (bad[0],))
W.wcons = oldc
print("cpu %.1fs" % time.process_time())
