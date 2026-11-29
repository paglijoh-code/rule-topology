#!/usr/bin/env python3
"""csim.py (M12 cproof): the compressed-strip machine for a two-layer push chain, layer 0.  Johnny Paglino.

A state is (s, phase, t):
  s      the reduced strip: rows a-m+1..a of layer 0 on [0, W), every long clean run cut to canonical length
         (CPROOF.md §7), the tail Q-periodic from its edge E;
  phase  (a+1-a1) mod P, the exit phase of the next row (layer 1 is P-periodic from a1, GS2X);
  t      one counter per long run of s: the real strip has t_i * Q more columns in run i.
One step computes row a+1 of s by the rule (R_0), maps the counters by the run map of Rule(b) (cert.py build, "best" J),
and re-reduces.  By Rule(b) the real strip at row a+1 is Expand(next state) (insertion commutes with the step).
The path of the machine depends on t only through the pattern [t_i > 0], so a recurrence of (s, phase, pattern) with
the positivity of every counter kept through the loop can be iterated (acceleration).

  csim.py NAME S0 S1 gper gpat A D Q0 Q1 b0 [amax]
checks the machine against the table on rows b0..A (Expand(state) == table), then runs it with acceleration to amax.
"""
import sys, os, time
import numpy as np
import re
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H)
import ctypes
try:
    _lib = ctypes.CDLL(os.path.join(H, "rowstep.so")) if not os.environ.get("CSIM_PY") else None
except OSError:
    _lib = None
if _lib is not None:
    _vp, _ci = ctypes.c_void_p, ctypes.c_int
    _lib.rowstep.argtypes = [_vp, _ci, _ci, _ci, ctypes.POINTER(_ci), _ci, _vp, _vp]; _lib.rowstep.restype = None
from cert import Strips, load, gs2, lastdef, INF, UNM


class Undetermined(Exception): pass


NMIN = 0          # Aff values range over the integers N >= NMIN


class Aff:
    """c + d N for every integer N >= NMIN."""
    __slots__ = ("c", "d")
    def __init__(self, c, d=0): self.c, self.d = int(c), int(d)
    def _o(self, o): return o if isinstance(o, Aff) else Aff(o)
    def __add__(self, o): o = self._o(o); return Aff(self.c + o.c, self.d + o.d)
    __radd__ = __add__
    def __sub__(self, o): o = self._o(o); return Aff(self.c - o.c, self.d - o.d)
    def __rsub__(self, o): return self._o(o) - self
    def __mul__(self, k): assert isinstance(k, int); return Aff(self.c * k, self.d * k)
    __rmul__ = __mul__
    def __neg__(self): return Aff(-self.c, -self.d)
    def __eq__(self, o): o = self._o(o); return self.c == o.c and self.d == o.d
    def __hash__(self): return hash((self.c, self.d))
    def __repr__(self): return "%d%+dN" % (self.c, self.d) if self.d else str(self.c)
    def fdiv(self, q):
        if self.d % q: raise Undetermined("floor division %r // %d" % (self, q))
        return Aff(self.c // q, self.d // q)


def ispos(v):
    if not isinstance(v, Aff):
        if v < 0: raise Undetermined("negative counter %d" % v)
        return v > 0
    lo = v.c + v.d * NMIN                                  # value at the smallest N
    if lo > 0 and v.d >= 0: return True
    if lo <= 0 and v.d <= 0:
        if lo == 0 and v.d == 0: return False
        raise Undetermined("negative counter %r" % v)
    raise Undetermined("sign of %r" % v)


def le0(v):
    return v <= 0 if not isinstance(v, Aff) else (v.c + v.d * NMIN <= 0 and v.d <= 0)


def nonneg(v): return v >= 0 if not isinstance(v, Aff) else ispos(v + 1)


def asint(v):
    if not isinstance(v, Aff): return int(v)
    if v.d: raise Undetermined("needs a constant: %r" % v)
    return v.c


def fdiv(v, q): return v.fdiv(q) if isinstance(v, Aff) else v // q


def amin(vs):
    """min of counters valid for every N >= 0 (one value below or equal to all others for every N)."""
    for v in vs:
        if all(le0(v - w) for w in vs): return v             # v - w <= 0 for every N
    raise Undetermined("min of %r" % (vs,))


class RS(Strips):
    """Strips without the class digest (the machine keeps its own state)."""
    def state(self, b, exact=False):
        m, Q, Lam = self.m, self.Q, self.Lam
        lr = [(g0, g1) for (g0, g1) in self.runs(b) if g1 - g0 > Lam - Q]
        return b, tuple(max(0, -(-(g1 - g0 - Lam) // Q)) for (g0, g1) in lr), lr


class Machine:
    def __init__(self, S0, Q, Lam, xrows, a1, P, Q1, q=None):
        """Q: period of the tail (periodic extension, room); q | Q: period of the counted runs (insertions)."""
        self.S = sorted(S0); self.m = max(S0); self.Q = Q; self.Lam = Lam; self.q = q = q or Q
        self._pr = {}; self._keep = []
        self.xrows = xrows; self.a1 = a1; self.P = P; self.Q1 = Q1
        self.xi = [int(lastdef((r[None, :-q] ^ r[None, q:]))[0]) for r in xrows]   # exit locks per phase

    def exitrow(self, ph, W):
        r = self.xrows[ph]; D = len(r)
        if W <= D: return r[:W].copy()
        out = np.empty(W, dtype=bool); out[:D] = r
        for d in range(D, W): out[d] = out[d - self.Q]
        return out

    def ext(self, s, W):
        """extend/truncate the strip s (m, W0) periodically to width W."""
        m, W0 = s.shape
        if W <= W0: return s[:, :W].copy()
        out = np.empty((m, W), dtype=bool); out[:, :W0] = s
        for d in range(W0, W): out[:, d] = out[:, d - self.Q]
        return out

    def row(self, s, x):
        if _lib is not None:
            m, W = s.shape; sc = np.ascontiguousarray(s, dtype=np.uint8); xc = np.ascontiguousarray(x, dtype=np.uint8)
            out = np.zeros(W, dtype=np.uint8); Sa = (ctypes.c_int * len(self.S))(*self.S)
            _lib.rowstep(sc.ctypes.data, m, W, self.Q, Sa, len(self.S), xc.ctypes.data, out.ctypes.data)
            return out.astype(bool)
        return self.row_py(s, x)

    def row_py(self, s, x):
        """row a+1 from the strip s = rows a-m+1..a (all on [0, W), Q-periodic past W - Q) and exit row x."""
        m, W = s.shape; Q = self.Q; v = x.copy()
        for k in self.S:
            up = s[m - k]                                    # row a+1-k
            j = np.arange(W) + k
            j = np.where(j >= W, j - Q * (-(-(j - W + 1) // Q)), j)
            v &= ~up[j]
        out = np.zeros(W, dtype=bool); S = self.S
        vl = v.tolist(); o = [False] * W
        for d in range(W):
            if not vl[d]: continue
            ok = True
            for k in S:
                if d >= k:
                    if o[d - k]: ok = False; break
                elif s[m + d - k, k - d]: ok = False; break   # mirror cell r(a+1+d-k, k-d)
            o[d] = ok
        return np.array(o, dtype=bool)

    def analyse(self, s, new, ph):
        """Strips view of strip s (row index m-1) and its successor (index m) on a mini table."""
        m = self.m; R = np.vstack([s, new[None, :]])
        X = np.vstack([np.ones_like(s), self.exitrow(ph, s.shape[1])[None, :]])
        T = RS(self.S, R, self.q, X=X, Lam=self.Lam)
        T.build(m - 1, m)
        return T

    def canon(self, s, runs, t):
        """cut each long run to canonical length: (Lam, Lam+Q] if it carries a counter, else as long as it is (if
        <= Lam + Q).  Returns new strip and counters.  Raises if a run with a counter starts left of an exit lock."""
        Q, Lam = self.q, self.Lam
        cols = []; newt = []; prev = 0; cut = []; sh = 0
        for (g0, g1), tt in zip(runs, t):
            L = g1 - g0
            if ispos(tt):                                      # c = max(0, ceil((L + tt Q - Lam)/Q) - 1)
                c = tt + (-(-(L - Lam) // Q) - 1)
                if not nonneg(c): c = 0
                dL = asint((tt - c) * Q)                       # columns to add (>0) or remove (<0), multiple of Q
            else:
                c = max(0, -(-(L - Lam) // Q) - 1); dL = -c * Q
            cols.append(np.arange(prev, g0))
            if dL >= 0:
                cols += [np.arange(g0, g0 + Q)] * (dL // Q) + [np.arange(g0, g1)]
            else:
                cols.append(np.arange(g0 - dL, g1))
            prev = g1; newt.append(c); cut.append((g0 + sh, g1 + sh + dL)); sh += dL
        self._cut = cut
        cols.append(np.arange(prev, s.shape[1]))
        idx = np.concatenate(cols)
        return s[:, idx], newt

    def start(self, R0, b0):
        """canonical state from table rows b0-m+1..b0."""
        m, Q = self.m, self.Q
        T = Strips(self.S, R0[b0 - m + 1:b0 + 2], Q, Lam=self.Lam)
        b = m - 1                                                 # row b0 in the slice
        E = int(T.E[b]); W = E + Q + 4 * m + 64
        Tq = RS(self.S, R0[b0 - m + 1:b0 + 2, :W], self.q, Lam=self.Lam)
        lr = [(g0, g1) for (g0, g1) in Tq.runs(b) if g1 - g0 > self.Lam - self.q]
        s = R0[b0 - m + 1:b0 + 1, :W].copy()
        s2, t = self.canon(s, lr, [0] * len(lr))
        return self.trim(s2), t

    def trim(self, s):
        m, Q = self.m, self.Q
        df = s[:, :-Q] ^ s[:, Q:]; anyd = df.any(0)
        E = (len(anyd) - int(np.argmax(anyd[::-1]))) if anyd.any() else 0
        W = E + Q + 4 * m + 64
        return self.ext(s, W)

    def step(self, s, ph, t):
        """one row.  Returns (s', ph', t') or raises ValueError (unmarked counter, room, exit lock)."""
        m, Q, Lam = self.m, self.Q, self.Lam
        W = s.shape[1]
        x = self.exitrow(ph, W)
        new = self.row(s, x)
        e = int(lastdef((new[None, :-Q] ^ new[None, Q:]))[0])
        if e + m > W - Q: raise ValueError("room: e %d W %d" % (e, W))
        if self.xi[ph % self.P] + m > W - Q: raise ValueError("room: exit lock %d W %d" % (self.xi[ph % self.P], W))
        pr = self._pr.get(id(s))
        T = self.analyse(s, new, ph)
        lr0 = T.lr[m - 1]
        if pr is not None and [tuple(r) for r in lr0] != pr:
            raise ValueError("long runs %s do not sit where the re-cut put the counters %s" % (lr0, pr))
        lr1 = T.lr[m]
        assert len(lr0) == len(t), (len(lr0), len(t))
        t1 = [0] * len(lr1)
        for i, v in enumerate(t):
            if not ispos(v): continue
            j = T.K[m - 1][i]
            if j == UNM: raise ValueError("counter on unmarked run")
            if j == INF and self.q != self.Q: raise ValueError("counter absorbed by the tail with q < Q")
            if j != INF: t1[j] += v
        for (g0, g1), v in zip(lr1, t1):
            if ispos(v) and g0 < self.xi[(ph) % self.P]: raise ValueError("counter left of exit lock")
        s1 = T.R[1:m + 1]
        s2, t2 = self.canon(s1, lr1, t1)
        s3 = self.trim(s2)
        if len(self._pr) > 64: self._pr.clear()
        self._pr[id(s3)] = self._cut; self._keep.append(s3); del self._keep[:-64]
        return s3, (ph + 1) % self.P, t2

    def expand(self, s, t):
        m, Q = self.m, self.q
        T = RS(self.S, np.vstack([s, s[-1:]]), Q, Lam=self.Lam)
        lr = [(g0, g1) for (g0, g1) in T.runs(m - 1) if g1 - g0 > self.Lam - Q]
        assert len(lr) == len(t)
        cols = []; prev = 0
        for (g0, g1), v in zip(lr, t):
            cols.append(np.arange(prev, g0)); cols += [np.arange(g0, g0 + Q)] * asint(v); prev = g0
        cols.append(np.arange(prev, s.shape[1]))
        return s[:, np.concatenate(cols)]


def key(s, ph, t):
    return s.tobytes() + repr((s.shape, ph, tuple(ispos(v) for v in t))).encode()


def run(M, s, ph, t, a, stop, check=None, amax=None):
    """run the machine with acceleration.  stop(njumps, a) -> True ends the run (tested after each jump).
    Returns (s, ph, t, a, jumps).  Works on int or Aff counters (then a is Aff too and every branch is checked for all N)."""
    seen = {}; hist = []; jumps = []
    while True:
        s, ph, t = M.step(s, ph, t); a = a + 1
        if check: check(a, s, t)
        k0 = key(s, ph, t); hist.append(list(t))
        if k0 in seen:
            i0, a0 = seen[k0]; p = asint(a - a0); kk = None; seg = hist[i0:]
            if len(set(len(h) for h in seg)) == 1:
                dl = [asint(seg[-1][i] - seg[0][i]) for i in range(len(t))]
                ks = []
                for i in range(len(t)):
                    col = [h[i] for h in seg]
                    if dl[i] > 0 and not all(ispos(v) for v in col): ks = None; break
                    if dl[i] < 0: ks.append(fdiv(amin(col) - 1, -dl[i]))
                if ks: kk = amin(ks)
            if kk is not None and amax is not None and not isinstance(kk, Aff): kk = min(kk, (amax - a) // p)
            if kk is not None and (kk > 0 if not isinstance(kk, Aff) else ispos(kk)):
                # Pivot check (cert.py H4).  Step the loop once more from the current state and require that every
                # position r moves by exactly dl: t_r' = seg[r] + dl, and that the strip comes back.  With the
                # sign pattern fixed (Lemma D) the loop is t -> A t + b with A fixed; F(t0) = t0 + dl and
                # F(t0 + dl) = t0 + 2 dl give A dl = dl, so F(t0 + j dl) = t0 + (j+1) dl at every position.
                sv, pv, tv = s, ph, list(t)
                for r in range(1, p + 1):
                    sv, pv, tv = M.step(sv, pv, tv)
                    if len(tv) != len(seg[r]) or any(not (x - y == d) for x, y, d in zip(tv, seg[r], dl)):
                        raise ValueError("pivot check fails at loop position %d of %d (row %r)" % (r, p, a))
                if not (sv.shape == s.shape and (sv == s).all() and pv == ph):
                    raise ValueError("pivot check: strip does not return (row %r)" % (a,))
                t = [v + kk * d for v, d in zip(t, dl)]; a = a + kk * p
                jumps.append((a, p, kk, dl, s, ph, list(t)))
                if check: check(a, s, t)
                seen = {}; hist = []
                if stop(len(jumps), a, s, ph, t): return s, ph, t, a, jumps
                continue
        seen[k0] = (len(hist) - 1, a)
        if len(seen) > 200000: seen = {}; hist = []
        if amax is not None and not isinstance(a, Aff) and a >= amax: return s, ph, t, a, jumps


if __name__ == "__main__":
    name = sys.argv[1]; S0 = [int(v) for v in sys.argv[2].split(",")]; S1 = [int(v) for v in sys.argv[3].split(",")]
    gper = int(sys.argv[4]); gpat = [int(v) for v in sys.argv[5].split(",")]
    A, D, Q, Q1, b0 = (int(v) for v in sys.argv[6:11])
    amax = int(sys.argv[11]) if len(sys.argv) > 11 else A
    tmp = os.environ.get("CPROOF_TMP", os.path.join(H, "tables"))
    R0, R1 = load(name, S0, S1, gper, gpat, A, D, Q, Q1, tmp)
    T1 = Strips(S1, R1, Q1); assert T1.p0()[0]
    a1, P = gs2(T1, gper); del T1
    q = int(os.environ.get("CSIM_Q", Q)); assert Q % q == 0 and q % Q1 == 0
    Lam = int(os.environ.get("CPROOF_LAM", 2 * q + 8 * max(S0)))
    xrows = [~R1[a] for a in range(a1, a1 + P)]
    M = Machine(S0, Q, Lam, xrows, a1, P, Q1, q)
    print("Q", Q, "q", q, "Lam", Lam, "P", P, "a1", a1, flush=True)
    s, t = M.start(R0, b0); ph = (b0 + 1 - a1) % P; a = b0
    t0 = time.time(); stat = [0, 0]
    def check(a, s, t):
        if isinstance(a, Aff) or a >= A or a % 50: return
        ex = M.expand(s, t); w = min(ex.shape[1], D - Q); stat[0] += 1
        if not np.array_equal(ex[:, :w], R0[a - M.m + 1:a + 1, :w]): stat[1] += 1; print("MISMATCH at", a, flush=True)
    import pickle
    jf = os.path.join(tmp, "%s.%s-%s.q%d.L%d.b%d.a%d.jumps.pkl" % (name, sys.argv[2], sys.argv[3], q, Lam, b0, amax))
    if os.path.exists(jf):
        with open(jf, "rb") as f: s, ph, t, a, J = pickle.load(f)
    else:
        s, ph, t, a, J = run(M, s, ph, t, a, stop=lambda n, a, *r: a >= amax, check=check, amax=amax)
        with open(jf, "wb") as f: pickle.dump((s, ph, t, a, J), f)
    print("concrete run rows", b0, "..", a, " table checks", stat[0], "mismatches", stat[1], " jumps", len(J),
          " %.0fs" % (time.time() - t0), flush=True)
    for j in J[-6:]: print("  jump to a", j[0], "p", j[1], "k", j[2], "delta", j[3], "t", j[6])
    pj = {}
    for n, (aj, p, kk, dl, sj, phj, tj) in enumerate(J):
        pj.setdefault(key(sj, phj, tj), []).append(n)
    # Replay.  Pick a late jump n1 with key K0 and the previous jump n0 with the same key; Delta = t(n1) - t(n0).
    # For r = 1, 2, ... (raised when a floor division needs it) the symbolic start is
    #     X(N) = t(n1) + (N - 1) r Delta,  N >= 1,      so X(1) = t(n1) is the concrete jump (base case);
    # the replay runs until the r-th return to K0 and CLOSES if it ends at X(N + 1) for every N >= 1 (induction step).
    from math import gcd
    N1 = int(os.environ["CSIM_N1"]) if "CSIM_N1" in os.environ else None
    R0M = int(os.environ.get("CSIM_R", 1)); NM = int(os.environ.get("CSIM_NMIN", 1))
    done = False; tried = set()
    for n1 in range(len(J) - 1, len(J) // 3, -1):          # latest rounds first: closest to the asymptotic regime
        aj, p, kk, dl, sj, phj, tj = J[n1]; K0 = key(sj, phj, tj)
        prev = [n for n in pj[K0] if n < n1]
        if not prev or K0 in tried: continue
        tried.add(K0); n0 = prev[-1]; Dl = [v1 - v0 for v0, v1 in zip(J[n0][6], tj)]
        if any(d < 0 for d in Dl) or not any(Dl): continue
        if N1 is not None and n1 != N1: continue
        g = 0
        for d in Dl: g = gcd(g, d)
        Dl = [d // g for d in Dl]                           # primitive unit of growth
        r = R0M
        while r <= 140:
            D = [r * d for d in Dl]
            ts = [Aff(v - d, d) for v, d in zip(tj, D)]
            target = [Aff(v, d) for v, d in zip(tj, D)]
            hits = [0]
            def stop(n, a, s_, p_, t_):
                if key(s_, p_, t_) != K0: return False
                hits[0] += 1
                return list(t_) == target or hits[0] >= 400 or any(
                    isinstance(x, Aff) and x.d == y.d and x.c > y.c for x, y in zip(t_, target))
            NMIN = NM
            try:
                s3, ph3, t3, a3, J3 = run(M, sj, phj, ts, Aff(0), stop=stop)
            except Undetermined as ex:
                msg = str(ex); NMIN = 0
                if msg.startswith("floor division"):
                    dd, qq = re.search(r"([+-]\d+)N // (\d+)", msg).groups(); dd, qq = abs(int(dd)), int(qq)
                    r *= qq // gcd(dd, qq); continue
                print("  replay from jump %d (a %d, r %d, Delta %s from jump %d) fails: %s" % (n1, aj, r, Dl, n0, msg)); break
            except ValueError as ex:
                NMIN = 0; print("  replay from jump %d (a %d, r %d) fails: %s" % (n1, aj, r, ex)); break
            NMIN = 0
            ok = s3 is not None and all(v3 == Aff(v, d) for v3, v, d in zip(t3, tj, D))
            print("  replay from jump %d (a %d, r %d, unit %s, NMIN %d): %s  counters %s -> %s  rows %r, %d jumps, %d returns" %
                  (n1, aj, r, Dl, NM, "CLOSED" if ok else "not closed", ts, t3, a3, len(J3), hits[0]), flush=True)
            if ok:
                print("THEOREM (machine): state K0 at row %d with counters t(n1) = %s; for every N >= %d the state K0 with "
                      "counters %s returns (after %d visits to K0) to K0 with N+1; that takes %r rows"
                      % (aj, tj, NM, ts, hits[0], a3))
                done = True
            break
        if done: break
    if not done: print("no closed round found")
