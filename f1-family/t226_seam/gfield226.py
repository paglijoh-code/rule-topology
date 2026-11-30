"""gfield226.py : the glued field G of T226 (closed form, concrete version) and the window comparison on the B_b triangle T.
G(a,J) = Phi(a,J) (T223, arrival row a_f) if J < cut(a), F(a,J) (T32 Fform) if J >= cut(a), where
  a_f = r_k0 - N k0 - 2h   (r_k = T32 record row (7n^2+8n-13)/2 + c(k-2)(k+7)/2, c = Nh),
  cut(a) = lamL + i - 2[i >= n],  i = a mod h,  lamL = N k0 + 1   (the edge of round k0).
Run: nice .venv/bin/python -I m11/t226_seam/gfield226.py window NLIST [k0]   (k0 default 8 for n = 11, 6 otherwise)
 window: per n, blocks of T (dependency triangle of the cert39 B_b box) where the window differs from G (must be 0), the same over all
   blocks of the B_b rows (the 'third structure' shows up there, outside T), and a_f(record law) vs a_f(window events)."""
import sys, os, time
H = os.path.dirname(os.path.abspath(__file__))
for p in ("../t223_lattice", "../t217_tiles", "../t39_F1uniform", "../t32_F1wall"): sys.path.insert(0, os.path.join(H, p))
import numpy as np, phi223, Fform
def rk(n, k):
    N = (n - 1) // 2; c = N * (n + 2)
    return (7 * n * n + 8 * n - 13) // 2 + c * (k - 2) * (k + 7) // 2
def af_rec(n, k0): return rk(n, k0) - (n - 1) // 2 * k0 - 2 * (n + 2)
def cut(n, k0, a):
    h = n + 2; i = a % h
    return (n - 1) // 2 * k0 + 1 + i - (2 if i >= n else 0)
def Gbits(n, k0, a, J, af=None):
    if af is None: af = af_rec(n, k0)
    if J < cut(n, k0, a): return phi223.bits(n, *phi223.phi(n, af, a, J))
    return set(int(r) for r in np.nonzero(Fform.F(np.full(n, a), n * J + np.arange(n), n))[0])
def window(nlist, k0=None):
    import cone223
    from tiles217 import getZ, labfield, events
    for n in nlist:
        t0 = time.process_time(); N = (n - 1) // 2; h = n + 2
        kk = k0 if k0 is not None else (8 if n == 11 else 6)
        D, G = getZ(n, kk); Z = G["Z"]; Uk = D["Uk"]; Ue = D["Ue"]; W = D["W"]; b0 = D["beta0"]
        a_lo = (Uk - W) // 2; a_hi = Ue // 2 + 1; JM = W // n
        Lab, Code = labfield(Z, Uk, n, a_lo, a_hi, JM)
        ev = events(Lab, a_lo); afw = [e for e in ev if e[1] == 0 and e[2] == N][0][0]
        af = af_rec(n, kk)
        B = cone223.box(n, D); rows = sorted({a for a, J in B})
        U0 = min(2 * a + n * J for a, J in B); S = max(2 * a + 2 * (n * J + n - 1) for a, J in B)
        badT = nT = outT = 0; badR = set(); nR = 0
        for a in range(a_lo, a_hi):
            inrow = rows[0] <= a <= rows[-1]
            for J in range(JM):
                inT = not (2 * a + n * J + n - 1 < U0 - n - 1 or 2 * a + 2 * n * J > S)
                if not (inT or inrow): continue
                if Lab[a - a_lo, J] == -98:
                    outT += inT; continue
                g = sum(1 << r for r in Gbits(n, kk, a, J, af))
                bad = int(Code[a - a_lo, J]) != g
                if inT: nT += 1; badT += bad
                if inrow: nR += 1; (badR.add(a - af) if bad else None)
        print("n=%d k0=%d a_f(record law)=%d a_f(window)=%d | T: %d blocks, window != G: %d, T-blocks outside window %d | all blocks of B_b rows: %d, "
              "rows (a-a_f) with window != G: %d %s | cpu %.1fs" % (n, kk, af, afw, nT, badT, outT, nR, len(badR), sorted(badR)[:12],
                                                                   time.process_time() - t0), flush=True)
if __name__ == "__main__":
    if sys.argv[1] == "window": window(list(map(int, sys.argv[2].split(","))), int(sys.argv[3]) if len(sys.argv) > 3 else None)

def back(nlist, k0=None):
    """[computed] how far back (in u) the window equals G inside the light cone u + d <= S of B_b: the largest u <= U0 - 1 carrying a
    cell (u, d), u + d <= S, d < W, with window != G (U* - 1), so window = G on {U* <= u, u + d <= S}; also the (a - a_f, J) of that cell."""
    import cone223
    from tiles217 import getZ
    for n in nlist:
        t0 = time.process_time(); N = (n - 1) // 2; h = n + 2
        kk = k0 if k0 is not None else (8 if n == 11 else 6)
        D, G = getZ(n, kk); Z = G["Z"]; Uk = D["Uk"]; W = D["W"]
        af = af_rec(n, kk); B = cone223.box(n, D)
        U0 = min(2 * a + n * J for a, J in B); S = max(2 * a + 2 * (n * J + n - 1) for a, J in B)
        cache = {}
        def g(u, d):
            a = (u - d) // 2; J, r = divmod(d, n)
            if (a, J) not in cache: cache[(a, J)] = Gbits(n, kk, a, J, af)
            return int(r in cache[(a, J)])
        worst = None
        for u in range(U0 - 1, Uk - 1, -1):
            for d in range(u % 2, min(S - u, W - 1) + 1, 2):
                if int(Z[u - Uk, d]) != g(u, d): worst = (u, d); break
            if worst: break
        if worst:
            u, d = worst; a = (u - d) // 2
            print("n=%d k0=%d U0=%d S=%d | window = G on all cells with u + d <= S, u >= %d (U0 - %d); first mismatch going back: u=%d d=%d (a-a_f=%d, J=%d, cut=%d) | cpu %.1fs"
                  % (n, kk, U0, S, u + 1, U0 - u - 1, u, d, a - af, d // n, cut(n, kk, a), time.process_time() - t0), flush=True)
        else: print("n=%d no mismatch down to Uk=%d" % (n, Uk))
if __name__ == "__main__" and sys.argv[1] == "back": back(list(map(int, sys.argv[2].split(","))), int(sys.argv[3]) if len(sys.argv) > 3 else None)
