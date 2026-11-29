"""front.py : one-sided ('right') and two-sided ('band') healing certificates for a phase of wall 2 (NOTES.md s2).
right: P forced on [b1, b1+2m) in all rows; unknown on [b1-Lb, b1). Measures the healing front: in row r the
  least f with V == P on [b1-f, b1).
band : P forced on [b0-2m, b0) and [b1, b1+2m) in all rows; unknown on [b0, b1) of width w. Healed iff the last m
  rows of the band are all known and equal to P.
usage: front.py phase mode T Lb|wmax [tstep] """
import sys, os, json, time
import numpy as np
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H)
import prop
S = [1, 2, 4, 7, 9, 10, 12]; n = 7; m = 12; Q = 154
name, mode, T, L = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
pat = np.load(os.path.join(H, "pat_w2_%s.npy" % name)).astype(np.int8); a0 = int(open(os.path.join(H, "pat_w2_%s.a0" % name)).read())
tau = len(pat)
# alignment classes modulo the self-symmetries of the phase
sym = [(t, s) for t in range(tau) for s in range(Q) if all((np.roll(pat[k], -s) == pat[(k + t) % tau]).all() for k in range(tau))]
seen = set(); classes = []
for t in range(tau):
    for b in range(Q):
        if (t, b) in seen: continue
        classes.append((t, b))
        for (dt, ds) in sym:
            seen.add(((t + dt) % tau, (b - ds) % Q))   # P(a+dt, d) = P(a, d+ds)  => (t+dt, b-ds) equivalent
NR = T + m; out = []; t0 = time.process_time()
WL = [int(x) for x in sys.argv[5].split(",")] if len(sys.argv) > 5 else list(range(1, L + 1))
def Pgrid(t, dlo, dhi):
    a = a0 + t + np.arange(NR)[:, None]; d = np.arange(dlo, dhi)[None, :]
    return pat[(a - a0) % tau, d % Q]
for (t, b) in classes:
    base = 3000 + b                                  # absolute column with b mod Q (b1 or b0)
    if mode == "right":
        b1 = base; dlo, dhi = b1 - L, b1 + 2 * m
        Pv = Pgrid(t, dlo, dhi); forced = np.zeros((NR, dhi - dlo), bool); forced[:, L:] = True
        rule = np.ones_like(forced)
        V, contra, it = prop.propagate(S, n, NR, dlo, dhi, forced, Pv, rule)
        ok = (V == Pv)
        f = []
        for r in range(NR):
            bad = np.flatnonzero(~ok[r, :L]); f.append(int(L - 1 - bad[-1]) if len(bad) else L)
        out.append({"t": t, "b": b, "contra": bool(contra), "it": it, "front": f[::max(1, T // 40)], "fend": f[-1]})
    else:
        res = []
        for w in WL:
            b0 = base; b1 = b0 + w; dlo, dhi = b0 - 2 * m, b1 + 2 * m
            Pv = Pgrid(t, dlo, dhi); forced = np.ones((NR, dhi - dlo), bool); forced[:, 2 * m:2 * m + w] = False
            V, contra, it = prop.propagate(S, n, NR, dlo, dhi, forced, Pv, np.ones_like(forced))
            ok = (V == Pv)[:, 2 * m:2 * m + w]
            healrow = None
            for r in range(m, NR - m + 1):
                if ok[r:r + m].all(): healrow = r; break
            res.append([w, bool(contra), healrow])
        out.append({"t": t, "b": b, "band": res})
    print(json.dumps(out[-1]), flush=True)
print(json.dumps({"phase": name, "mode": mode, "T": T, "L": L, "nclasses": len(classes), "nsym": len(sym),
                  "cpu": round(time.process_time() - t0, 1)}))
