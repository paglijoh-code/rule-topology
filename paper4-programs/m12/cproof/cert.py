#!/usr/bin/env python3
"""cert.py (M12 cproof): Theorem P with a periodic exit (CPROOF.md) for a two-layer push chain
Sub(S0) -> Sub(S1) -> [g(a)=g(b)].  Copied from m11/t149_prop/prop.py (unchanged there) and generalised.  Johnny Paglino.

  nice .venv/bin/python -I m12/cproof/cert.py NAME S0 S1 gper gpat A D Q0 Q1 [astart]

Steps:
  rows     exact row tables of both layers (rows.c), periodic extension past column D, made exact by (P0) (Lemma 0).
  layer 1  (P0) with Q1; exit [g(a) != g(a+d)] is Q1-periodic (gpre = 0, gper | Q1).  GS2: R1_{a+P} = R1_a for m1 rows
           from a1 >= m1 with gper | P  =>  layer 1 is P-periodic in a from a1 (GS2X).
  layer 0  (P0) with Q0, the exit row x_a = 1 - R1_a: its last Q0-defect xi_a is added to the lock.  Classes carry the
           exit phase (b+1-a1) mod P, so every class equality forces P | p.  A run is marked only if g0 >= xi_{b+1} (X).
  search / verify / predict as in prop.py.
"""
import sys, os, hashlib, time
import numpy as np
H = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, H)
import subprocess

INF = -1          # pi value: the window lies in the periodic tail (counter discarded)
UNM = -2          # run not marked


def lastdef(df):
    W = df.shape[1]; anyd = df.any(1)
    return np.where(anyd, W - np.argmax(df[:, ::-1], 1), 0)


class Strips:
    def __init__(self, S, R, Q, X=None, phase=None, Lam=None):
        """R: rows (A+1, D).  X: exit rows (A+1, D) as 0/1 (None: exit already Q-periodic everywhere).
        phase(b): the exit phase of row b+1 (None: one phase)."""
        self.S = sorted(S); self.A = R.shape[0] - 1; self.D = D = R.shape[1]; self.Q = Q; self.m = m = max(S)
        A = self.A
        self.Lam = Lam if Lam else 2 * Q + 8 * m
        if self.Lam < Q: sys.exit("ABORT: Lam = %d < Q = %d. Theorem P is proved only for Lam >= Q (T158 referee: reduced runs of length in (Lam-Q, Lam] must be nonempty); a pass below Q proves nothing." % (self.Lam, Q))
        self.jmode = "best"; self.R = R; self.phase = phase if phase else (lambda b: 0)
        self.df = R[:, :D - Q] ^ R[:, Q:]                      # df[a,d]: column d of row a is a Q-defect
        W = D - Q
        self.xi = lastdef(X[:, :D - Q] ^ X[:, Q:]) if X is not None else np.zeros(A + 1, dtype=np.int64)
        self.e = np.maximum(lastdef(self.df), self.xi)         # row a and its exit row are Q-periodic on [e_a, W + Q)
        sdf = self.df.copy()
        for k in range(1, m):
            sdf[k:] |= self.df[:-k]
        self.sdf = sdf                                         # strip defects, strip b = rows b-m+1..b
        anyd = sdf.any(1)
        self.E = np.where(anyd, W - np.argmax(sdf[:, ::-1], 1), 0)

    def p0(self, upto=None):
        """Row lock (Lemma 1) for rows 0..upto (default all): returns (ok, max lock point, min room)."""
        upto = self.A if upto is None else upto
        m = self.m; W = self.D - self.Q; f = np.zeros(self.A + 1, dtype=np.int64); room = W
        for a in range(upto + 1):
            F = max(m, int(f[max(0, a - m):a].max()) if a else m)
            f[a] = max(F, int(self.e[a]))                      # row a clean on [f_a, f_a + m) inside the computed part
            room = min(room, W - (f[a] + m))
        self.f = f
        return room >= 0, int(f.max()), int(room)

    def runs(self, b):
        """maximal clean runs of strip b inside [m, E_b), as (g0, g1)."""
        m = self.m; E = int(self.E[b])
        if E <= m: return []
        c = ~self.sdf[b, m:E]
        ed = np.flatnonzero(np.diff(np.concatenate([[0], c.view(np.int8), [0]])))
        return [(int(ed[i]) + m, int(ed[i + 1]) + m) for i in range(0, len(ed), 2)]

    def state(self, b, exact=False):
        """(key, counters, long runs).  key is a digest of the reduced strip, or the reduced strip itself (exact)."""
        m, Q, Lam = self.m, self.Q, self.Lam; E = int(self.E[b])
        rs = self.runs(b); lr = [(g0, g1) for (g0, g1) in rs if g1 - g0 > Lam - Q]
        cnt = tuple(max(0, -(-(g1 - g0 - Lam) // Q)) for (g0, g1) in lr)
        top = E + Q + m
        assert top <= self.D, "table too narrow"
        keep = np.ones(top, dtype=bool); pos = []; sh = 0
        for (g0, g1), t in zip(lr, cnt):
            keep[g0:g0 + t * Q] = False; pos.append((g0 - sh, g1 - sh - t * Q)); sh += t * Q
        red = self.R[b - m + 1:b + 1, :top][:, keep]
        raw = red.tobytes() + repr((red.shape, pos, self.phase(b))).encode()
        return (raw if exact else hashlib.blake2b(raw, digest_size=16).digest()), cnt, lr

    def build(self, b0, b1):
        """states, marks and run maps for rows b0..b1 (marks need row b+1, so b1 < A)."""
        m = self.m
        self.b0, self.b1 = b0, b1; ids = {}
        self.cls = {}; self.cnt = {}; self.lr = {}; self.K = {}
        for b in range(b0, b1 + 1):
            key, cnt, lr = self.state(b)
            self.cls[b] = ids.setdefault(key, len(ids)); self.cnt[b] = np.array(cnt, dtype=np.int64); self.lr[b] = lr
        self.ncls = len(ids)
        for b in range(b0, b1):
            E1 = int(self.E[b + 1]); nx = self.lr[b + 1]; pi = []
            for (g0, g1) in self.lr[b]:
                if g0 < self.xi[b + 1]: pi.append(UNM); continue     # (X): exit row b+1 Q-periodic on [g0, inf)
                if self.jmode == "right":                      # M11: J_i = [g1-2m, g1-m), clean in row b+1
                    w0, w1 = g1 - 2 * m, g1 - m
                    if w0 < g0 or self.df[b + 1, w0:w1].any(): pi.append(UNM); continue
                    if w0 >= E1: pi.append(INF); continue
                    j = [k for k, (h0, h1) in enumerate(nx) if h0 <= w0 and w1 <= h1]
                    pi.append(j[0] if j else UNM); continue
                # "best": any window J of length m inside [g0, g1-m) that lies in the tail [E_{b+1}, inf) or in a long run
                # of strip b+1 (so J is clean in row b+1).  Lemma A* allows any such J (CPROOF.md, Rule(b)'); tail first,
                # else the longest target run, ties to the left.
                if min(g1 - m, 10 ** 9) - max(g0, E1) >= m: pi.append(INF); continue
                best = UNM; bl = -1
                for k, (h0, h1) in enumerate(nx):
                    if min(g1 - m, h1) - max(g0, h0) >= m and h1 - h0 > bl: best, bl = k, h1 - h0
                pi.append(best)
            self.K[b] = pi

    def push(self, b, D):
        """transport D (vector on the long runs of strip b) one row; None if a run in supp D is not marked."""
        out = np.zeros(len(self.lr[b + 1]), dtype=np.int64)
        for i, v in enumerate(D):
            if v == 0: continue
            j = self.K[b][i]
            if j == UNM: return None
            if j != INF: out[j] += v
        return out

    def push_many(self, b, p, D):
        for k in range(p):
            D = self.push(b + k, D)
            if D is None: return None
        return D


def search(T, astar, hmax=200, pmax=4000):
    """find a** and pivots.  Rows after a** are used only as a hint for nu, where the table has them."""
    occ = {}
    for b in range(T.b0, T.b1 + 1): occ.setdefault(T.cls[b], []).append(b)
    for aend in [x for x in occ[T.cls[astar]] if x > astar][:6]:
        D0 = T.cnt[aend] - T.cnt[astar]
        if (D0 < 0).any() or not D0.any(): continue
        b, x, D = astar, aend, D0.copy(); hist = {astar: D0.copy()}; xs = {astar: aend}; piv = []; ok = True; lastfail = -1
        while b < aend and ok:
            nd = T.push(b, D)
            if nd is not None:
                b += 1; x += 1; D = nd; hist[b] = D.copy(); xs[b] = x; continue
            if b <= lastfail or len(piv) >= hmax: ok = False; break
            lastfail = b; found = None
            lo = max(astar, piv[-1][0] + piv[-1][1] if piv else astar, b - pmax)
            for beta in range(b - 1, lo - 1, -1):
                nxt = [y for y in occ[T.cls[beta]] if beta < y <= b][:1]
                if not nxt: continue
                p = nxt[0] - beta; delta = T.cnt[beta + p] - T.cnt[beta]; Db = hist[beta]
                if not delta.any(): continue
                nus = []
                nu = 1
                while ((Db + nu * delta) >= 0).all() and nu < 10 ** 6: nus.append(nu); nu += 1
                for nu in reversed(nus):
                    D2 = Db + nu * delta; x2 = xs[beta] + nu * p
                    if x2 <= T.b1 and (T.cls[x2] != T.cls[beta] or not np.array_equal(T.cnt[x2] - T.cnt[beta], D2)): continue
                    if not pivot_ok(T, beta, p, Db, D2): continue
                    found = (beta, p, nu, D2); break
                if found: break
            if not found: ok = False; break
            beta, p, nu, D2 = found; piv.append((beta, p, nu)); b = beta; x = xs[beta] + nu * p; D = D2.copy()
            hist[b] = D.copy(); xs[b] = x
        if ok and np.array_equal(D, D0):
            return dict(astar=astar, aend=aend, piv=piv)
    return None


def pivot_ok(T, beta, p, Dm, Dp):
    """H4: supports of D- and D+ are marked on rows beta..beta+p-1 and the run map of the iteration fixes both."""
    for v in (Dm, Dp):
        w = T.push_many(beta, p, v)
        if w is None or len(w) != len(v) or not np.array_equal(w, v): return False
    return True


def verify(T, cert):
    """H1-H4 from rows <= a** only; classes compared exactly.  Returns (ok, D0, list of D at pivots, Theta_a)."""
    a0, a1, piv = cert["astar"], cert["aend"], cert["piv"]
    def same(b, c): return T.state(b, exact=True)[0] == T.state(c, exact=True)[0]
    ok0, _, _ = T.p0(min(a1 + 1, T.A))
    if not ok0: return False, "P0 on rows <= a**"
    if any(nu < 1 for (_, _, nu) in piv): return False, "nu < 1"
    if not same(a0, a1): return False, "H1 class"
    D0 = T.cnt[a1] - T.cnt[a0]
    if (D0 < 0).any(): return False, "H1 sign"
    b = a0; D = D0.copy(); out = []
    for (beta, p, nu) in piv:
        if beta < b or beta + p > a1: return False, "pivot order"
        D = T.push_many(b, beta - b, D)
        if D is None: return False, "H3 mark before pivot %d" % beta
        if not same(beta, beta + p): return False, "H2 class"
        delta = T.cnt[beta + p] - T.cnt[beta]; D2 = D + nu * delta
        if (D2 < 0).any(): return False, "H3 sign"
        if not pivot_ok(T, beta, p, D, D2): return False, "H4"
        out.append((beta, p, nu, delta.tolist(), D.tolist(), D2.tolist())); b = beta; D = D2
    D = T.push_many(b, a1 - b, D)
    if D is None: return False, "H3 mark after last pivot"
    if not np.array_equal(D, D0): return False, "H3 closure"
    return True, D0, out, sum(nu * p for (_, p, nu) in piv)


def predict(T, cert, upto):
    """yield (row, witness row, counters) for every row from a* on, as Theorem P states them."""
    a0, a1, piv = cert["astar"], cert["aend"], cert["piv"]; D0 = T.cnt[a1] - T.cnt[a0]
    x = a0; N = 0
    while x <= upto:
        b = a0; D = N * D0
        for (beta, p, nu) in piv + [(a1, 0, 0)]:
            for k in range(beta - b):
                yield x, b + k, T.cnt[b + k] + D
                D = T.push(b + k, D); x += 1
                if x > upto: return
            b = beta
            if p:
                delta = T.cnt[beta + p] - T.cnt[beta]
                for j in range(N * nu):
                    Dj = D.copy()
                    for k in range(p):
                        yield x, beta + k, T.cnt[beta + k] + Dj
                        Dj = T.push(beta + k, Dj); x += 1
                        if x > upto: return
                    D = D + delta
        N += 1


def gs2(T, gper, Pmax=2000):
    """layer-1 GS2X: least (a1, P) with gper | P, a1 >= m and R_{a+P} = R_a on all D columns for a = a1..a1+m-1.
    Full-window agreement is full agreement: both rows are Q-periodic from lock points f + m <= D - Q (P0)."""
    m = T.m; R = T.R
    for a1 in range(m, T.A // 2):
        for P in range(gper, Pmax + 1, gper):
            if a1 + P + m - 1 > T.A: break
            if all(np.array_equal(R[a], R[a + P]) for a in range(a1, a1 + m)):
                return a1, P
    return None


def load(name, S0, S1, gper, gpat, A, D, Q0, Q1, tmp):
    out = os.path.join(tmp, name)
    if not (os.path.exists(out + ".0") and os.path.getsize(out + ".0") == (A + 1) * D):
        subprocess.run(["nice", "-n", "10", os.path.join(H, "rows"), str(A), str(D), "2", str(Q0), str(Q1),
                        ",".join(map(str, S0)), ",".join(map(str, S1)), "0", str(gper), ",".join(map(str, gpat)), out], check=True)
    return [np.fromfile(out + ".%d" % i, dtype=np.uint8).reshape(A + 1, D).astype(bool) for i in (0, 1)]


if __name__ == "__main__":
    name = sys.argv[1]; S0 = [int(v) for v in sys.argv[2].split(",")]; S1 = [int(v) for v in sys.argv[3].split(",")]
    gper = int(sys.argv[4]); gpat = [int(v) for v in sys.argv[5].split(",")]
    A, D, Q, Q1 = (int(v) for v in sys.argv[6:10])
    assert len(gpat) == gper and Q1 % gper == 0 and Q % Q1 == 0
    t0 = time.process_time()
    tmp = os.environ.get("CPROOF_TMP", os.path.join(H, "tables"))
    os.makedirs(tmp, exist_ok=True)
    R0, R1 = load(name, S0, S1, gper, gpat, A, D, Q, Q1, tmp)
    print("chain", name, S0, "->", S1, "-> g", gpat, " A", A, "D", D, "Q0", Q, "Q1", Q1)
    # layer 1
    T1 = Strips(S1, R1, Q1)
    ok, fmax, room = T1.p0()
    print("layer 1 (P0):", "PASS" if ok else "FAIL", "max lock point", fmax, "min room", room)
    if not ok: sys.exit(2)
    g = gs2(T1, gper)
    if not g: print("layer 1 GS2: no period found"); sys.exit(2)
    a1, P = g
    print("layer 1 GS2X: R1_{a+P} = R1_a for a = %d..%d, P = %d (gper | P, a1 >= m1 = %d): PASS -> layer 1 is P-periodic from row %d" % (a1, a1 + T1.m - 1, P, T1.m, a1))
    # layer 0
    lam = int(os.environ["CPROOF_LAM"]) if os.environ.get("CPROOF_LAM") else None
    T = Strips(S0, R0, Q, X=~R1, phase=lambda b: (b + 1 - a1) % P if b + 1 >= a1 else ("pre", b), Lam=lam); m = T.m
    del T1, R1
    ok, fmax, room = T.p0()
    print("layer 0 (P0) with exit locks: ", "PASS" if ok else "FAIL", "max lock point", fmax, "min room", room, "max exit lock", int(T.xi.max()))
    if not ok: sys.exit(2)
    b0 = max(2 * m, a1); T.build(b0, A - 1)
    print("strips", b0, "..", A - 1, "classes", T.ncls, "max long runs", max(len(v) for v in T.lr.values()), "Lam", T.Lam)
    starts = [int(sys.argv[10])] if len(sys.argv) > 10 else range(max(b0, A // 16), A - 1, max(1, A // 800))
    cert = None
    for a in starts:
        cert = search(T, a)
        if cert: break
    if not cert:
        print("no certificate found"); sys.exit(1)
    res = verify(T, cert)
    if not res[0]:
        print("verify FAIL:", res[1]); sys.exit(1)
    _, D0, pv, Th = res
    L = cert["aend"] - cert["astar"]
    assert cert["astar"] + 1 >= a1 and L % P == 0 and all(p % P == 0 for (_, p, _) in cert["piv"])
    print("certificate: a* =", cert["astar"], " a** =", cert["aend"], " round length", L, " D0 =", D0.tolist())
    for (beta, p, nu, delta, Dm, Dp) in pv:
        print("  pivot beta = %d  p = %d  nu = %d  delta = %s  D- = %s  D+ = %s" % (beta, p, nu, delta, Dm, Dp))
    print("verify H1-H4 + exit conditions (a*+1 >= a1, P | L, P | p_k) (rows <= a** only, exact classes): PASS   Theta =", Th)
    if Th:
        from fractions import Fraction
        c = Fraction(2 * (Q * int(D0.sum())) ** 2, Th)
        print("constant 2 (Q |D0|)^2 / Theta =", c, "=", float(c), " sqrt =", float(c) ** 0.5)
    upto = A - 1; nrow = 0; bad = 0; first = None
    for x, b, cc in predict(T, cert, upto):
        nrow += 1
        if T.cls[x] != T.cls[b] or not np.array_equal(T.cnt[x], cc):
            bad += 1
            if first is None: first = x
    print("prediction: rows", cert["astar"], "..", upto, ":", nrow, "rows,", bad, "state mismatches", "" if first is None else "first at %d" % first)
    a = cert["astar"]; N = 0; rs = []
    while a <= upto:
        rs.append((N, a, int(T.E[a]))); a += L + N * Th; N += 1
    print("round starts (N, a_N, strip edge E):", rs)
    print("cpu %.1f s" % (time.process_time() - t0))
