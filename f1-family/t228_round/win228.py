"""win228.py NLIST [K1] : [computed] the cert39 window against the round fields Gamma_k (lib228.gamcode).  Johnny Paglino, 2026-11-28.
Domains (blocks (a, J), v_k = a - J - a_f(k) + N - 1 = h q_k + s_k):  Dom_k = {q_{k-1} >= -2, q_k <= 0},  Core_k = {q_{k-1} >= -1, q_k <= -1}.
Base round kb = least k >= K1 (default 4) whose band  B(kb) = {q_{kb-1} = -2}  lies inside the window rows (u >= ustar + 1).
Per n it reports
  base   : blocks of B(kb) inside the window and how many differ from Gamma_kb       (the only input the induction needs)
  rounds : for k = kb, kb+1, ...: blocks of Dom_k inside the window, mismatches window != Gamma_k   (consequence; must be 0)
  Sigma  : T226's start strip Sigma = {U0-n-1 <= u < U0, 0 <= d <= S-u}: its blocks lie in Omega = union of Core_k (k >= kb), and
           Gamma = G_k0 there (closed forms only).
The window is built from Ukeep = 2 (a_f(kb-1) - N + 1 - 2h) - 2 (memory), with zgen unchanged (lib228.getwin)."""
import sys, os, time
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H)
import numpy as np, lib228 as L

def kbase(n, D, K1):
    N = (n - 1) // 2; h = n + 2; k = K1
    while 2 * (L.af_rec(n, k - 1) - N + 1 - 2 * h) < D["ustar"] + 1: k += 1
    return k
def qk(n, k, A, J):
    N = (n - 1) // 2; h = n + 2
    return (A - J - L.af_rec(n, k) + N - 1) // h
def run(n, K1=4):
    t0 = time.process_time(); N = (n - 1) // 2; h = n + 2; k0 = L.k0def(n)
    D = L.c39.params(n, k0, **L.certov(n)); kb = kbase(n, D, K1)
    Uk = max(D["ustar"] + 1, 2 * (L.af_rec(n, kb - 1) - N + 1 - 2 * h) - 2)
    D, Z, Uk = L.getwin(n, k0, Uk, strict=False); W = D["W"]; JM = W // n; Ue = D["Ue"]
    a_lo = (Uk - n * JM) // 2 - 1; a_hi = Ue // 2 + 1
    Lab, Code = L.labfield(Z, Uk, n, a_lo, a_hi, JM)
    A = np.arange(a_lo, a_hi)[:, None] + 0 * np.arange(JM)[None, :]; Jg = 0 * A + np.arange(JM)[None, :]
    inw = Lab != -98
    out = {"n": n, "k0": k0, "kb": kb, "Ukeep": Uk, "viol": L.VIOL[n]}
    k = kb; rounds = []
    while True:
        qm, qq = qk(n, k - 1, A, Jg), qk(n, k, A, Jg)
        dom = (qm >= -2) & (qq <= 0) & inw
        if not dom.any(): break
        g = L.gamcode(n, k, A, Jg)
        mism = dom & (Code != g)
        if k == kb:
            band = (qm == -2) & inw
            out["base"] = (int(band.sum()), int((band & (Code != g)).sum()))
        fcol = int(max(L.cut(n, k, np.arange(h))) + N) < JM        # Gamma_k = F on every J >= JM (the held F columns)
        rounds.append((k, int(dom.sum()), int(mism.sum())) + (() if fcol else ("Fcol FAIL",)))
        k += 1
    out["rounds"] = rounds
    out["Sigma"] = sigma(n, D, kb); out["cpu"] = time.process_time() - t0
    return out
def sigma(n, D, kb):
    """Sigma in Omega and Gamma = G_k0 on Sigma: closed forms only (no window), so it runs for large n."""
    N = (n - 1) // 2; k0 = L.k0def(n)
    import cone223
    B = cone223.box(n, D)
    U0 = min(2 * a + n * J for a, J in B); S = max(2 * a + 2 * (n * J + n - 1) for a, J in B)
    blocks = set()
    for u in range(U0 - n - 1, U0):
        for d in range(u % 2, S - u + 1, 2): blocks.add(((u - d) // 2, d // n))
    bl = np.array(sorted(blocks)); Ab, Jb = bl[:, :1], bl[:, 1:]
    inO = np.zeros(len(bl), bool); gam = np.zeros(len(bl), np.int64)
    for k in range(kb, kb + 12):
        core = ((qk(n, k - 1, Ab, Jb) >= -1) & (qk(n, k, Ab, Jb) <= -1))[:, 0]
        sel = core & ~inO
        if sel.any(): gam[sel] = L.gamcode(n, k, Ab, Jb)[:, 0][sel]; inO |= core
    G = L.Gcode(n, k0, Ab, Jb)[:, 0]
    return (len(bl), int((~inO).sum()), int((inO & (gam != G)).sum()))
if __name__ == "__main__" and sys.argv[1] == "sigma":      # win228.py sigma NLIST [K1]: Sigma part only, kb from the cert params
    K1 = int(sys.argv[3]) if len(sys.argv) > 3 else 4
    for n in map(int, sys.argv[2].split(",")):
        t0 = time.process_time(); D = L.c39.params(n, L.k0def(n), **L.certov(n)); kb = kbase(n, D, K1)
        print("n=%d kb=%d | Sigma: %d blocks, outside Omega %d, Gamma != G_k0 %d | cpu %.1fs" % ((n, kb) + sigma(n, D, kb) + (time.process_time() - t0,)), flush=True)
elif __name__ == "__main__":
    K1 = int(sys.argv[2]) if len(sys.argv) > 2 else 4
    for n in map(int, sys.argv[1].split(",")):
        o = run(n, K1)
        print("n=%d zgen check-strip violations %d | " % (o["n"], o["viol"]) + "n=%d k0=%d kb=%d Ukeep=%d | base B(kb): %d blocks, window != Gamma_kb: %d | rounds (k, Dom_k blocks in window, mismatches): %s | "
              "Sigma: %d blocks, outside Omega %d, Gamma != G_k0 %d | cpu %.1fs" % (o["n"], o["k0"], o["kb"], o["Ukeep"], o["base"][0], o["base"][1],
              o["rounds"], *o["Sigma"], o["cpu"]), flush=True)
