"""phaselib.py : extract a bulk phase (Q-periodic in d, tau-periodic in a) from the true table and verify it is an
exact solution of the bulk rule x(a,d) = [n not| d] prod_s (1-x(a-s,d+s))(1-x(a,d-s))."""
import numpy as np
def rowpat(R, a, lo, Q):
    r = R[a, lo:lo + Q]; out = np.zeros_like(r); out[(np.arange(lo, lo + Q)) % Q] = r; return out
def extract(R, a0, lo, Q, tmax=200):
    """least tau with rowpat(a0+tau) == rowpat(a0) and the block periodic over 3 periods; returns pat[tau][Q]."""
    for tau in range(1, tmax):
        ok = all((rowpat(R, a0 + k, lo, Q) == rowpat(R, a0 + k + tau, lo, Q)).all() for k in range(2 * tau))
        if ok: return np.array([rowpat(R, a0 + k, lo, Q) for k in range(tau)], dtype=np.int8), tau
    return None, None
def verify(pat, a0, Q, S, n, rows=None):
    """check the bulk rule on the periodic pattern, all residues, rows a0..a0+3tau."""
    tau = len(pat); bad = 0
    P = lambda a, d: int(pat[(a - a0) % tau][d % Q])
    for a in range(a0 + 20, a0 + 20 + 3 * tau):
        for d in range(1000, 1000 + Q):
            v = 0 if d % n == 0 else int(all(P(a - s, d + s) == 0 and P(a, d - s) == 0 for s in S))
            bad += v != P(a, d)
    return bad
