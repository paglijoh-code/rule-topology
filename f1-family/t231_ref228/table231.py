"""table231.py NLIST KLIST : independent check that the round field Gamma_k of T228 equals the TRUE F1 table on Core_k.
Johnny Paglino, 2026-11-28.  Track T231 (referee of T228).

Independent of lib228 / lat223 / phi223 / Fform / zgen / cert39:
  * the table is built here from its definition (m11/THEOREM.md section 0): S1 = {1, 2, n, n+1},
    W(x, y) = 1 iff x != y (mod n) and W(x-s, y) = 0 and W(x, y-s) = 0 for every s in S1 in range, W symmetric,
    computed from x = y = 0 by anti-diagonals x + y = const (both reads lie on an earlier anti-diagonal);
    cell (a, d) of T228 is W(a, a + d), block (a, J) holds residues r of d = nJ + r;
  * Phi is coded here from the text of m11/t223_lattice/LATTICE.md section 2, F from the label rule of T32
    (oddl / evenl, F1WALL / RESULT section 2 fact 3), combs from their definition, Gamma_k from T228 RESULT.md section 1,
    a_f(k) from the record law r_k as written in RESULT.md / T226.
lib228.gamcode is imported ONLY as a second comparand (column 'lib'), never to build anything used in column 'own'.
Reports per (n, k): blocks of Core_k = {q_{k-1} >= -1, q_k <= -1}, 0 <= J <= Nk + 4n, and mismatches table != own Gamma_k,
table != lib228 Gamma_k, own != lib; also on B(k) = {q_{k-1} = -2} and on Dom_k = {q_{k-1} >= -2, q_k <= 0}.
Run (repo root): nice .venv/bin/python -I m11/t231_ref228/table231.py 11,17,23 4,5,6,7,8"""
import sys, os, time
import numpy as np

def consts(n):
    N = (n - 1) // 2; h = n + 2; return N, h
def rk(n, k):
    N, h = consts(n); c = N * h
    return (7 * n * n + 8 * n - 13) // 2 + c * (k - 2) * (k + 7) // 2
def af(n, k): N, h = consts(n); return rk(n, k) - N * k - 2 * h
def cut(n, k, i): N, h = consts(n); return N * k + 1 + i - 2 * (i >= n)

def combset(n, m):
    return frozenset(r for r in range(1, n) if ((r - m) % 3 == 0 and r <= m) or ((r - m - 1) % 3 == 0 and r >= m + 4))
def mask(S): return sum(1 << r for r in S)
def phi_content(n, q, s, J):
    """LATTICE.md section 2, line by line."""
    N, h = consts(n)
    if s <= N - 1:                                  # even class
        if J > N - 1 - s - q: return ("C", n - 2 - 2 * s) if s >= 1 else ("C", -1)
        return ("C", n - 5 - 2 * s)
    if s == N: return ("C", -1)
    if q <= 0:
        if s <= 2 * N: return ("C", 2 * n - 3 - 2 * s)
        if s == 2 * N + 1: return ("C", -3)
        return ("C", -2)
    if s == N + 1: return ("C", -3)                 # q >= 1
    if s == 2 * N + 2: return ("C", -2)
    if q >= N:
        if s == N + 2: return ("C", -2)
        return ("C", 2 * n - 2 * s)
    x = N + 1 + q                                   # 1 <= q <= N-1
    if s == N + 2: return ("T", -2) if q == 1 else ("C", -2)
    if s < x: return ("C", 2 * n - 2 * s)           # N+3 <= s < x
    if s == x: return ("D", 2 * n - 3 - 2 * s)
    if s <= 2 * N: return ("C", 2 * n - 3 - 2 * s)
    return ("C", -3)                                # s = 2N+1
def content_mask(n, kind, m):
    S = set(combset(n, m))
    if kind == "D": S.discard(m + 4)
    if kind == "T": S.discard(n - 3)
    return mask(S)
def phi(n, afv, a, J):
    N, h = consts(n); v = a - J - afv + N - 1
    return content_mask(n, *phi_content(n, v // h, v % h, J))
def F(n, a, J):
    N, h = consts(n); i = a % h
    oddl = lambda t: (2 * t) % (n - 1) - 1
    evenl = lambda t: (2 * t) % (n - 1) - 2
    lab = oddl(J - i - 1) if i < n else (evenl(J) if i == n else evenl(J - 1))
    return mask(combset(n, lab))
def gamma(n, k, a, J):
    """RESULT.md section 1."""
    N, h = consts(n); i = a % h
    x = a - af(n, k - 1); l = x - (n + 1) * N
    new = (J <= l) or (l >= cut(n, k - 1, i))
    if new: return phi(n, af(n, k), a, J) if J < cut(n, k, i) else F(n, a, J)
    cs = cut(n, k, i) if i < n else cut(n, k - 1, i)
    return phi(n, af(n, k - 1), a, J) if J < cs else F(n, a, J)

def table(n, Amax, Bmax):
    """W[x, y] for 0 <= x <= y <= Bmax, x <= Amax (uint8, the rest unused)."""
    S = (1, 2, n, n + 1); B1 = Bmax + 1
    W = np.zeros((Amax + 1) * B1, np.uint8)
    for u in range(0, Amax + Bmax + 1):
        x = np.arange(max(0, u - Bmax), min(u // 2, Amax) + 1)
        if len(x) == 0: continue
        y = u - x
        bad = np.zeros(len(x), bool)
        for s in S:
            ok = x >= s
            bad[ok] |= W[(x[ok] - s) * B1 + y[ok]] == 1
            ok = y >= s
            yy = y[ok] - s; xx = x[ok]
            lo = np.minimum(xx, yy); hi = np.maximum(xx, yy)
            bad[ok] |= W[lo * B1 + hi] == 1
        W[x * B1 + y] = ((y - x) % n != 0) & ~bad
    return W.reshape(Amax + 1, B1)

def qk(n, k, a, J):
    N, h = consts(n); return (a - J - af(n, k) + N - 1) // h

def run(n, ks, kb):
    N, h = consts(n); t0 = time.process_time()
    JMx = N * max(ks) + 4 * n
    Amax = JMx + af(n, max(ks)) - N + h; Bmax = Amax + n * (JMx + 2)
    W = table(n, Amax, Bmax); tt = time.process_time() - t0
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "t228_round"))
    import lib228
    out = []
    for k in ks:
        JM = N * k + 4 * n
        lo_a = af(n, k - 1) - N + 1 - 2 * h                      # q_{k-1} >= -2 at J = 0
        stats = {"core": [0, 0, 0, 0], "B": [0, 0, 0, 0], "dom": [0, 0, 0, 0]}; ctl = [0, 0]
        first = None
        for J in range(0, JM + 1):
            a_hi = J + af(n, k) - N + 1 + h - 1                  # q_k <= 0
            As = np.arange(lo_a + J, a_hi + 1)
            As = As[As >= 0]
            lib = lib228.gamcode(n, k, As[:, None], np.full((len(As), 1), J))[:, 0]
            for idx, a in enumerate(As):
                a = int(a); qm, qq = qk(n, k - 1, a, J), qk(n, k, a, J)
                if qm < -2 or qq > 0: continue
                d0 = n * J
                tc = int(sum(int(W[a, a + d0 + r]) << r for r in range(n)))
                g = gamma(n, k, a, J); gl = int(lib[idx])
                row = (tc != g, tc != gl, g != gl)
                keys = ["dom"] + (["core"] if (qm >= -1 and qq <= -1) else []) + (["B"] if qm == -2 else [])
                for key in keys:
                    st = stats[key]; st[0] += 1
                    for t in range(3): st[1 + t] += row[t]
                if "core" in keys:                               # controls: one Phi translate alone, cut at cut_k
                    ctl[0] += tc != (phi(n, af(n, k - 1), a, J) if J < cut(n, k, a % h) else F(n, a, J))
                    ctl[1] += tc != (phi(n, af(n, k), a, J) if J < cut(n, k, a % h) else F(n, a, J))
                if "core" in keys and row[0] and first is None: first = (a, J, qm, qq, bin(tc), bin(g))
        out.append((k, stats, first))
        print("n=%d k=%d%s | Core_k blocks %d: table!=own %d, table!=lib %d, own!=lib %d | B(k) %d: %d %d %d | Dom_k %d: %d %d %d"
              " | controls (must be > 0): table != Phi_{k-1}|F %d, table != Phi_k|F %d%s"
              % (n, k, " (kb)" if k == kb else "", *stats["core"], *stats["B"], *stats["dom"], *ctl,
                 "" if first is None else " | first core mismatch (a,J,q_{k-1},q_k,table,own) %s" % (first,)), flush=True)
    print("n=%d table %dx%d built in %.1fs, total cpu %.1fs" % (n, Amax + 1, Bmax + 1, tt, time.process_time() - t0), flush=True)
    return out

if __name__ == "__main__":
    ns = list(map(int, sys.argv[1].split(","))); ks = list(map(int, sys.argv[2].split(",")))
    KB = {11: 7}
    for n in ns: run(n, ks, KB.get(n, 4))
