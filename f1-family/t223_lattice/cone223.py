"""cone223.py : the two per-n checks that turn lat223's theorem (Phi solves the table rule) into "table = Phi on B_b".
 cone223.py window NLIST   (e.g. 11,17,23,29) -- needs the cert window (lib217.getZ):
   In cell coordinates (u = 2a + d, d): U0 = least u of a B_b cell (box |2a + nJ + n/2 - b0| <= hb, nJ <= wb), S = max of u + d over B_b.
   Incoming-front check (IF): the true table equals Phi on the start strip U0-n-1 <= u < U0, d >= 0, u + d <= S (cell by cell).
   Cone lemma (LATTICE.md 3, [proved]): then table = Phi on {u >= U0-n-1, u + d <= S}, which contains B_b.
   Also prints a_f from the window and 2a_f - b0 against -(n^2+2n+3)/2.
 cone223.py seam NLIST     -- on B_b rows the window is Phi (left of the out-front) and F (right of it), overlap >= 1 block
 cone223.py lattice NMAX   -- Phi only (no window): the K-shift violation runs of Phi starting in the B_b box (window width, as tiles217), with
   a_f := (b0 - (n^2+2n+3)/2)/2 (the arrival formula, T217); counts runs (T217: n+5), J0 = 0 runs (N, lengths N..1, period n+1),
   last arrival 2a_last - b0 (T217: (n^2-6n-9)/2), and the X blocks of Phi in the box (tracks: launch rows, period n+3, count).
"""
import sys, os, time
H = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, H); sys.path.insert(0, os.path.join(H, "..", "t217_tiles")); sys.path.insert(0, os.path.join(H, "..", "t39_F1uniform"))
import phi223

def box(n, D):
    b0 = D["beta0"]; hb = D["hb"]; wb = D["wb"]
    out = []
    for J in range(wb // n + 1):
        # |2a + nJ + n/2 - b0| <= hb  <=>  b0 - hb - n/2 - nJ <= 2a <= b0 + hb - n/2 - nJ
        lo = b0 - hb - n / 2 - n * J; hi = b0 + hb - n / 2 - n * J
        a = int(lo // 2) - 1
        while 2 * a < lo: a += 1
        while 2 * a <= hi: out.append((a, J)); a += 1
    return out

def window(nlist):
    import numpy as np
    from tiles217 import getZ, labfield, events
    for n in nlist:
        t0 = time.process_time(); N = (n - 1) // 2
        D, G = getZ(n); Z = G["Z"]; Uk = D["Uk"]; Ue = D["Ue"]; W = D["W"]; b0 = D["beta0"]
        a_lo = (Uk - W) // 2; a_hi = Ue // 2 + 1; JM = W // n
        Lab, Code = labfield(Z, Uk, n, a_lo, a_hi, JM)
        ev = events(Lab, a_lo); af = [e for e in ev if e[1] == 0 and e[2] == N][0][0]
        w = [1 << r for r in range(n)]
        code = lambda a, J: sum(w[r] for r in phi223.bits(n, *phi223.phi(n, af, a, J)))
        B = box(n, D)
        # cell coordinates (u = 2a + d, d).  U0 = least u of a B_b cell, S = max u + d over B_b cells.
        U0 = min(2 * a + n * J for a, J in B); S = max(2 * a + 2 * (n * J + n - 1) for a, J in B)
        pc = {}
        def phicell(u, d):
            a = (u - d) // 2; J, r = divmod(d, n)
            if (a, J) not in pc: pc[(a, J)] = phi223.bits(n, *phi223.phi(n, af, a, J))
            return int(r in pc[(a, J)])
        ns = bad = outside = 0
        for u in range(U0 - n - 1, U0):                     # start strip: n+1 values of u below U0, all d >= 0 with u + d <= S
            for d in range(u % 2, S - u + 1, 2):
                if not (Uk <= u < Ue and d < W): outside += 1; continue
                ns += 1; bad += int(Z[u - Uk, d]) != phicell(u, d)
        bb = sum(int(Code[a - a_lo, J]) != code(a, J) for a, J in B if Lab[a - a_lo, J] != -98)
        print("n=%d a_f=%d 2a_f-b0=%d (formula %d) | B_b: %d blocks, u >= U0=%d, u+d <= S=%d | start strip u in [%d,%d], u+d <= S: %d cells, %d differ from Phi, "
              "%d outside window | B_b blocks differing from Phi %d | cpu %.1fs" % (n, af, 2 * af - b0, -(n * n + 2 * n + 3) // 2, len(B), U0, S, U0 - n - 1, U0 - 1,
                                                                                ns, bad, outside, bb, time.process_time() - t0), flush=True)

def lattice(nmax):
    import cert39 as c39
    bad = []
    for n in range(11, nmax + 1, 6):
        N = (n - 1) // 2; h = n + 2
        D = c39.params(n, 8 if n == 11 else 6); b0 = D["beta0"]
        assert (b0 - (n * n + 2 * n + 3) // 2) % 2 == 0
        af = (b0 - (n * n + 2 * n + 3) // 2) // 2
        B = set(box(n, D))
        lab = lambda a, J: phi223.phi(n, af, a, J)
        runs = []          # K-shift violations (a,J) -> (a+1,J+1) as runs in J over the whole window width (as tiles217.events), kept if the start is in B_b
        JM = D["W"] // n
        for a in sorted({a for a, J in B}):
            Js = [J for J in range(JM - 1) if lab(a, J) != lab(a + 1, J + 1)]
            i = 0
            while i < len(Js):
                j = i
                while j + 1 < len(Js) and Js[j + 1] == Js[j] + 1: j += 1
                if (a, Js[i]) in B: runs.append((a, Js[i], j - i + 1))
                i = j + 1
        z = [r for r in runs if r[1] == 0]
        per = {z[i + 1][0] - z[i][0] for i in range(len(z) - 1)}
        X = sorted((a - J, phi223.phi(n, af, a, J)) for a, J in B if phi223.phi(n, af, a, J)[0] in "DT")
        tr = sorted({t for t, _ in X}); tper = {tr[i + 1] - tr[i] for i in range(len(tr) - 1)}
        ok = (len(runs) == n + 5 and len(z) == N and [r[2] for r in z] == list(range(N, 0, -1)) and per == {n + 1}
              and 2 * z[-1][0] - b0 == (n * n - 6 * n - 9) // 2 and z[0][0] == af)
        if not ok: bad.append(n)
        if n <= 47 or not ok or n == nmax:
            print("n=%d runs in B_b %d (n+5=%d) | J0=0 runs %d, lengths %d..%d, periods %s, 2a_first-b0=%d, 2a_last-b0=%d ((n^2-6n-9)/2=%d) | "
                  "X tracks in B_b: %d (launch rows tau=a-J), periods %s, first tau-a_f=%d | %s" % (n, len(runs), n + 5, len(z), z[0][2], z[-1][2], sorted(per),
                  2 * z[0][0] - b0, 2 * z[-1][0] - b0, (n * n - 6 * n - 9) // 2, len(tr), sorted(tper), tr[0] - af if tr else 0, "ok" if ok else "DEVIATES"), flush=True)
    print("lattice n = 11..%d: deviating n %s" % (nmax, bad))

def seam(nlist):
    """[computed] on every row a of the B_b box: the window row is Phi on J <= e1(a) and F (T32 Fform, the bulk solution) on J >= f0(a)
    (up to the window width); reports min overlap e1 - f0 + 1 (>= 1 means every window block of the row is Phi or F) and the out-front
    data f0(a) - (a - a_f) as a function of a mod h."""
    import numpy as np
    sys.path.insert(0, os.path.join(H, "..", "t32_F1wall")); import Fform
    from tiles217 import getZ, labfield
    for n in nlist:
        t0 = time.process_time(); N = (n - 1) // 2; h = n + 2
        D, G = getZ(n); Z = G["Z"]; Uk = D["Uk"]; Ue = D["Ue"]; W = D["W"]; b0 = D["beta0"]
        a_lo = (Uk - W) // 2; a_hi = Ue // 2 + 1; JM = W // n
        Lab, Code = labfield(Z, Uk, n, a_lo, a_hi, JM)
        af = (b0 - (n * n + 2 * n + 3) // 2) // 2
        w = np.array([1 << r for r in range(n)], dtype=np.int64); rr = np.arange(n)
        B = box(n, D); rows = sorted({a for a, J in B})
        minov = None; worst = None; noncov = 0; fo = {}
        for a in rows:
            ia = a - a_lo; ok = [J for J in range(JM) if Lab[ia, J] != -98]
            ph = {J: sum(1 << r for r in phi223.bits(n, *phi223.phi(n, af, a, J))) for J in ok}
            fc = {J: int((Fform.F(np.full(n, a), n * J + rr, n).astype(np.int64) * w).sum()) for J in ok}
            e1 = ok[0] - 1
            for J in ok:
                if int(Code[ia, J]) != ph[J]: break
                e1 = J
            f0 = ok[-1] + 1
            for J in reversed(ok):
                if int(Code[ia, J]) != fc[J]: break
                f0 = J
            ov = e1 - f0 + 1
            if minov is None or ov < minov: minov = ov; worst = a
            if ov < 1: noncov += 1
            fo.setdefault((a - af) % h, set()).add(f0 - (a - af) if f0 <= ok[-1] else None)
        print("n=%d B_b rows %d | min overlap (blocks where window = Phi = F) %d at row a-a_f=%d | rows with a block neither Phi nor F: %d | "
              "f0-(a-a_f) single-valued per (a-a_f) mod h: %s | cpu %.1fs" % (n, len(rows), minov, worst - af, noncov,
              all(len(v) == 1 for v in fo.values()), time.process_time() - t0), flush=True)

if __name__ == "__main__":
    if sys.argv[1] == "window": window(list(map(int, sys.argv[2].split(","))))
    elif sys.argv[1] == "seam": seam(list(map(int, sys.argv[2].split(","))))
    else: lattice(int(sys.argv[2]))
