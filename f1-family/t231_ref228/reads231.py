"""reads231.py NLIST KLIST : independent check of T228's hand facts 4-5 (reads stay near, Omega closed under reads) and of the
overlap step Gamma_k = Gamma_{k+1} on {q_k in [-2, 0]}.  Johnny Paglino, 2026-11-28.  Track T231 (referee of T228).
Uses only table231's own closed forms (no lib228).  For every block (a, J) of Core_k (0 <= J <= Nk + 4n), every residue r >= 1
and every s in {1, 2, n, n+1}, the three reads of the table rule (THEOREM.md section 0, in (a, d) = (x, y - x)):
   (a, d - s) if d >= s;  (a + d - s, s - d) if d < s (reflection);  (a - s, d + s)
are mapped to blocks and checked:
   dv    : v(read) - v(cell) in [-h, +1]   (fact 4)
   dom   : read in Dom_k = {q_{k-1} >= -2, q_k <= 0}
   where : read in Core_k, or q_k = 0 and read in Core_{k+1}, or q_{k-1} = -2 and (read in Core_{k-1} if k-1 >= kb, else B(kb))
   du    : u(read) < u(cell) and J(read) >= 0
   (reads landing on residue 0 (d' = 0 mod n) are counted apart: such cells are 0 in every field, so their position is irrelevant)
   zones : seam j = J - lambda_{k-1} - i: cells with j > 2n+5 have reads with j' >= N; cells with j <= -n-7 have reads j' <= -3
Also (overlap): own Gamma_k == own Gamma_{k+1} on every block with q_k in [-2, 0], 0 <= J <= N(k+1) + 4n.
Run (repo root): nice .venv/bin/python -I m11/t231_ref228/reads231.py overlap 29,35,...,101 4,...,12   (overlap only)
                 nice .venv/bin/python -I m11/t231_ref228/reads231.py 11,17,23,29,35,41,47 4,5,6,7,8,9,10"""
import sys, os, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from table231 import consts, af, gamma

def v(n, k, a, J): N, h = consts(n); return a - J - af(n, k) + N - 1
def q(n, k, a, J): return v(n, k, a, J) // (n + 2)
def incore(n, k, a, J): return q(n, k - 1, a, J) >= -1 and q(n, k, a, J) <= -1

def reads(n, a, J, r):
    d = n * J + r; u = 2 * a + d
    for s in (1, 2, n, n + 1):
        if d >= s: yield (a, d - s)
        else: yield (a + d - s, s - d)
        yield (a - s, d + s)

def check(n, k, kb=4):
    N, h = consts(n); lam = N * (k - 1) + 1
    bad = {"dv": 0, "dom": 0, "where": 0, "du": 0, "zoneF": 0, "zoneL": 0, "r0reads": 0, "r0_dJ": 0}; cells = 0; dvmin, dvmax = 0, 0
    for J in range(0, N * k + 4 * n + 1):
        lo = J + af(n, k - 1) - N + 1 - h            # q_{k-1} >= -1
        hi = J + af(n, k) - N                        # q_k <= -1
        for a in range(lo, hi + 1):
            if not incore(n, k, a, J): raise AssertionError((n, k, a, J))
            i = a % h; j = J - lam - i; v0 = v(n, k, a, J); u0 = 2 * a + n * J
            for r in range(1, n):
                cells += 1
                for (a2, d2) in reads(n, a, J, r):
                    J2 = d2 // n; dv = v(n, k, a2, J2) - v0
                    if d2 % n == 0:                      # residue-0 read: identically 0 in every field (illegal cell)
                        bad["r0reads"] += 1; bad["r0_dJ"] = max(bad["r0_dJ"], J2 - J); continue
                    dvmin = min(dvmin, dv); dvmax = max(dvmax, dv)
                    bad["dv"] += not (-h <= dv <= 1)
                    qm, qq = q(n, k - 1, a2, J2), q(n, k, a2, J2)
                    bad["dom"] += not (qm >= -2 and qq <= 0)
                    ok = incore(n, k, a2, J2)
                    if qq == 0: ok = ok or incore(n, k + 1, a2, J2)
                    if qm == -2: ok = ok or (incore(n, k - 1, a2, J2) if k - 1 >= kb else True)
                    bad["where"] += not ok
                    bad["du"] += not (2 * a2 + d2 < u0 + r and J2 >= 0 and d2 >= 0)
                    j2 = J2 - lam - a2 % h
                    if j > 2 * n + 5: bad["zoneF"] += j2 < N
                    if j <= -n - 7: bad["zoneL"] += j2 > -3
    return cells, bad, (dvmin, dvmax)

def overlap(n, k):
    N, h = consts(n); cnt = bad = 0; first = None
    for J in range(0, N * (k + 1) + 4 * n + 1):
        lo = J + af(n, k) - N + 1 - 2 * h; hi = J + af(n, k) - N + h      # q_k in [-2, 0]
        for a in range(lo, hi + 1):
            if not (-2 <= q(n, k, a, J) <= 0): continue
            cnt += 1
            if gamma(n, k, a, J) != gamma(n, k + 1, a, J):
                bad += 1
                if first is None: first = (a, J)
    return cnt, bad, first

if __name__ == "__main__" and sys.argv[1] == "overlap":      # reads231.py overlap NLIST KLIST : the overlap check alone
    t0 = time.process_time()
    for n in map(int, sys.argv[2].split(",")):
        res = [(k,) + overlap(n, k)[:2] for k in map(int, sys.argv[3].split(","))]
        print("n=%d overlap Gamma_k = Gamma_{k+1} on q_k in [-2,0], (k, blocks, differ): %s" % (n, res), flush=True)
    print("cpu %.1fs" % (time.process_time() - t0))
elif __name__ == "__main__":
    ns = list(map(int, sys.argv[1].split(","))); ks = list(map(int, sys.argv[2].split(",")))
    t0 = time.process_time()
    for n in ns:
        for k in ks:
            cells, bad, dv = check(n, k)
            oc, ob, of = overlap(n, k)
            print("n=%d k=%d | Core_k cells %d, read failures %s, dv range %s (h=%d) | overlap Gamma_k=Gamma_{k+1} on q_k in [-2,0]: %d blocks, %d differ%s"
                  % (n, k, cells, bad, dv, n + 2, oc, ob, "" if of is None else " first %s" % (of,)), flush=True)
    print("cpu %.1fs" % (time.process_time() - t0))
