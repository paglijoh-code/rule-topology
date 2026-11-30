"""pre268.py MODE ... : row preperiods of the closed-form field Y (T230 base230.ycode) of F1 = ({1,2,n,n+1}, n), n = 6M+5.
Johnny Paglino, 2026-11-28.  Track T268.
pre(a) = least d0 with Y(a, d) = Y(a, d + P) for all d >= d0, P = least tail period of row a (wallscan.c's definition).
Modes
  table N KLO KHI   : per T32 round k (round k = [rk(k), rk(k+1)), rk = lib228.rk), min/max of pre - p k and of the running max
                      M - p k, plus the least tail period seen; and per (i = a mod h) the offsets pre - n cut(a).
  census            : n = 11, compare pre_Y with the census pre array of the true table (m5d) on rows a < 1e5 outside T0.
"""
import sys, os, time, resource
H = os.path.dirname(os.path.abspath(__file__))
for p in ("../t228_round", "../t230_base"): sys.path.insert(0, os.path.join(H, p))
import numpy as np, lib228 as L, base230 as B
ROOT = os.path.abspath(os.path.join(H, "..", ".."))

def rowbits(n, a0, a1, JM):
    A = np.arange(a0, a1)[:, None] + 0 * np.arange(JM)[None, :]; Jg = 0 * A + np.arange(JM)[None, :]
    C = B.ycode(n, A, Jg)
    bits = ((C[:, :, None] >> np.arange(n)[None, None, :]) & 1).astype(np.int8).reshape(a1 - a0, JM * n)
    return bits
def pre_of(bits, n):
    N = (n - 1) // 2; p = n * N; D = bits.shape[1]
    tail = bits[:, D - 3 * p:]
    per = np.full(bits.shape[0], p)
    for c in sorted(x for x in range(1, p) if p % x == 0):
        ok = (tail[:, c:] == tail[:, :-c]).all(1) & (per == p)
        per[ok & (per == p)] = np.minimum(per[ok & (per == p)], c)
    pre = np.zeros(bits.shape[0], np.int64)
    for P in np.unique(per):
        sel = np.where(per == P)[0]
        diff = bits[sel, :D - P] != bits[sel, P:]
        last = np.where(diff.any(1), D - P - 1 - np.argmax(diff[:, ::-1], 1), -1)
        pre[sel] = last + 1
    assert (tail[:, p:] == tail[:, :-p]).all(), "tail not p-periodic: JM too small"
    return pre, per
def kround(n, a):
    k = 0
    while L.rk(n, k + 1) <= a: k += 1
    return k
def pres(n, a0, a1, chunk=2000):
    N = (n - 1) // 2; h = n + 2
    kmax = kround(n, a1) + 2
    JM = N * kmax + 2 * n + 4 * N + 8
    out = []; pers = []
    for s in range(a0, a1, chunk):
        e = min(a1, s + chunk)
        pr, pe = pre_of(rowbits(n, s, e, JM), n); out.append(pr); pers.append(pe)
    return np.concatenate(out), np.concatenate(pers)
def mem(): return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 2**20

def table(n, klo, khi):
    t0 = time.process_time(); N = (n - 1) // 2; h = n + 2; p = n * N
    a0, a1 = L.rk(n, klo), L.rk(n, khi + 1)
    pre, per = pres(n, a0, a1)
    a = np.arange(a0, a1); i = a % h
    Mx = np.maximum.accumulate(pre)
    print("n=%d p=%d rows [%d,%d) rounds %d..%d (T32 index) least tail periods %s" % (n, p, a0, a1, klo, khi, sorted(set(per.tolist()))))
    for k in range(klo, khi + 1):
        s = slice(L.rk(n, k) - a0, L.rk(n, k + 1) - a0)
        d = pre[s] - p * k; dm = Mx[s] - p * k
        print("  k=%d rows %d: pre-pk in [%d, %d] = [%s, %s] ; M-pk in [%d, %d]" % (k, s.stop - s.start, d.min(), d.max(),
              fmt(n, d.min()), fmt(n, d.max()), dm.min(), dm.max()), flush=True)
    print("cpu %.1fs maxrss %.0f MB" % (time.process_time() - t0, mem()))
    return a, pre
def fmt(n, x):
    N = (n - 1) // 2; p = n * N
    q, r = divmod(int(x), p)
    return "%dp%+dn%+d" % (q, r // n, r % n) if r % n else "%dp%+dn" % (q, r // n)
def census():
    n = 11; pre_true = np.fromfile(os.path.join(ROOT, "m5d/out/s2b/s1-2-11-12_g012345678910_p0.pre"), dtype=np.int32).astype(np.int64)
    a1 = min(len(pre_true), int(sys.argv[2]) if len(sys.argv) > 2 else 20000)
    t0 = time.process_time()
    pre, per = pres(n, 0, a1)
    d = np.where(pre != pre_true[:a1])[0]
    print("n=11 rows 0..%d: pre_Y != pre_X on %d rows; last such row %s (T0 rows end near 2.1 n^2 = %d)" % (a1, len(d), d.max() if len(d) else "-", int(2.12 * 121)))
    print("cpu %.1fs maxrss %.0f MB" % (time.process_time() - t0, mem()))
if __name__ == "__main__":
    m = sys.argv[1]
    if m == "table": table(int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]))
    elif m == "census": census()
