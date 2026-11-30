"""phi223.py : the closed-form boundary field Phi of T223 (LATTICE.md section 2), concrete version, and its comparison
with the true cert window (lib217.getZ, tiles217.labfield) of F1 at n.
Phi(a,J), J >= 0: tau = a - J, v = tau - a_f + N - 1 = h q + sigma (0 <= sigma < h).  Content = (kind, m):
 kind 'C' = comb C(m), 'D' = gap-7 comb D(m) = C(m) minus {m+4}, 'T' = C(-2) minus {n-3}.
Run: nice .venv/bin/python -I m11/t223_lattice/phi223.py N1,N2,...   (prints per n: a_f, kR-free comparison on the B_b box
and on the cone of the start strip; the first mismatch column per row)."""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "t217_tiles"))
def content(n, q, s, J):
    N = (n - 1) // 2
    if s <= N - 1:
        if J > N - 1 - s - q: return ("C", n - 2 - 2 * s if s >= 1 else -1)
        return ("C", n - 5 - 2 * s)
    if s == N: return ("C", -1)
    if q <= 0:
        if s <= 2 * N: return ("C", 2 * n - 3 - 2 * s)
        return ("C", -3 if s == 2 * N + 1 else -2)
    if s == N + 1: return ("C", -3)
    if s == 2 * N + 2: return ("C", -2)
    if q >= N:
        if s == N + 2: return ("C", -2)
        return ("C", 2 * n - 2 * s)
    x = N + 1 + q
    if s == N + 2: return ("T", -2) if q == 1 else ("C", -2)
    if s < x: return ("C", 2 * n - 2 * s)
    if s == x: return ("D", 2 * n - 3 - 2 * s)
    if s <= 2 * N: return ("C", 2 * n - 3 - 2 * s)
    return ("C", -3)
def phi(n, af, a, J):
    h = n + 2; N = (n - 1) // 2
    v = a - J - af + N - 1
    return content(n, v // h, v % h, J)
def bits(n, kind, m):
    """residue set of the content"""
    S = {r for r in range(1, n) if ((r - m) % 3 == 0 and r <= m) or ((r - m - 1) % 3 == 0 and r >= m + 4)}
    if kind == "D": S.discard(m + 4)
    if kind == "T": S.discard(n - 3)
    return S
if __name__ == "__main__":
    import numpy as np, time
    from tiles217 import getZ, labfield, events
    for n in map(int, sys.argv[1].split(",")):
        t0 = time.time(); h = n + 2; N = (n - 1) // 2
        D, G = getZ(n); Z = G["Z"]; Uk = D["Uk"]; Ue = D["Ue"]; W = D["W"]; b0 = D["beta0"]; hb = D["hb"]; wb = D["wb"]
        a_lo = (Uk - W) // 2; a_hi = Ue // 2 + 1; JM = W // n
        Lab, Code = labfield(Z, Uk, n, a_lo, a_hi, JM)
        ev = events(Lab, a_lo); af = [e for e in ev if e[1] == 0 and e[2] == N][0][0]
        w = [1 << r for r in range(n)]
        # code of Phi at (a,J)
        def code(a, J):
            k, m = phi(n, af, a, J); return sum(w[r] for r in bits(n, k, m))
        # per row: first J where the window disagrees with Phi (window blocks only)
        firstbad = {}
        for a in range(a_lo, a_hi):
            ia = a - a_lo
            for J in range(JM):
                if Lab[ia, J] == -98: continue
                if int(Code[ia, J]) != code(a, J): firstbad[a] = J; break
        # B_b box: blocks with |2a + nJ + n/2 - b0| <= hb and nJ <= wb
        nb = bad = 0
        for a in range(a_lo, a_hi):
            for J in range(JM):
                U = 2 * a + n * J
                if abs(U + n / 2 - b0) <= hb and n * J <= wb and Lab[a - a_lo, J] != -98:
                    nb += 1; bad += int(Code[a - a_lo, J]) != code(a, J)
        rows_b = [a for a in range(a_lo, a_hi) if any(abs(2 * a + n * J + n / 2 - b0) <= hb and n * J <= wb for J in range(JM))]
        fbB = [firstbad.get(a, JM) for a in rows_b]
        print("n=%d a_f=%d 2a_f-b0=%d (-(n^2+2n+3)/2=%d) | B_b blocks %d, Phi mismatches %d | B_b rows %d..%d, min first-mismatch J over those rows %d (B_b J <= %d) | %.1fs"
              % (n, af, 2 * af - b0, -(n * n + 2 * n + 3) // 2, nb, bad, rows_b[0], rows_b[-1], min(fbB), wb // n, time.time() - t0), flush=True)
