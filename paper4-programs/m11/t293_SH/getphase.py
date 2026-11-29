import sys, os, numpy as np
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H)
import phaselib as pl
R = np.load(os.path.join(H, "R_w2.npy")); Q = 154; S = [1, 2, 4, 7, 9, 10, 12]; n = 7
for name, a0, lo in (("R", 36000, 450), ("L", 36000, 30), ("L2", 36750, 300), ("Rb", 39000, 300), ("F", 36000, 1200)):
    pat, tau = pl.extract(R, a0, lo, Q)
    if pat is None: print(name, "no period"); continue
    print(name, a0, lo, "tau", tau, "density", round(pat.mean(), 3), "rule mismatches", pl.verify(pat, a0, Q, S, n))
    np.save(os.path.join(H, "phase_w2_%s.npy" % name), np.concatenate([[[a0, tau]], pat[:, :2] * 0], axis=0)[:1])
    np.save(os.path.join(H, "pat_w2_%s.npy" % name), pat); open(os.path.join(H, "pat_w2_%s.a0" % name), "w").write(str(a0))
