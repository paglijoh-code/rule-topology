"""f1corner277.py : task 2 calibration.  Run the generic guesser on F1's corner (rows a < 2m = 2n+2, blocks J <= 3N+4)
with REF = T32's far field F; train on TRAIN n, check on HELD n.  Does not read psi235.
Johnny Paglino, 2026-11-28.  Track T277.
 f1corner277.py fit TRAIN HELD [out.pkl]     e.g.  fit 11,17,23,29 35,41,47,53,59,65,71"""
import sys, os, time, pickle, resource
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H)
for p in ("../t235_corner", "../t32_F1wall", "../t228_round", "../t230_base"): sys.path.insert(0, os.path.join(H, p))
import numpy as np
import guess277 as G
from corner235 import xcells
import Fform

def Jmax(n): return 2 * n + 4
def tab(n): return xcells(n, 2 * n + 2, n * (Jmax(n) + 1))
def REF(n, a, J):
    d = n * J + np.arange(n); return Fform.F(np.full(n, a), d, n)
def data(nlist):
    return G.build(tab, nlist, lambda n: range(2 * n + 2), lambda n: range(Jmax(n) + 1), lambda n: n, 3,
                   lambda n: (n - 5) // 6, REF)

if __name__ == "__main__":
    train = [int(x) for x in sys.argv[2].split(",")]; held = [int(x) for x in sys.argv[3].split(",")]
    nval = int(os.environ.get("NVAL", "1")); val = train[len(train) - nval:] if nval else []; fit = train[:len(train) - nval]
    print("fit on", fit, "validate on", val, "held out", held)
    out = sys.argv[4] if len(sys.argv) > 4 else os.path.join(H, "runs", "f1corner_DL.pkl")
    G.MINSUP = int(os.environ.get('MINSUP', len(fit) - 1)); print('MINSUP', G.MINSUP)
    t0 = time.process_time()
    D = data(train + held); TM = {(n - 5) // 6 for n in fit}; VM = {(n - 5) // 6 for n in val}; HM = {(n - 5) // 6 for n in held}
    print("data built %.1fs" % (time.process_time() - t0), flush=True)
    allDL = {}; tot_rules = 0; stuck = 0; bad = 0; npts = 0
    for cls in sorted(D):
        d = D[cls]
        print("class (a mod 3, J mod 3) =", cls, "points", len(d.M), flush=True)
        if os.environ.get("ALG", "tree") == "tree":
            DL = G.fit_tree(d, TM | VM, verbose=True); R = [r for r in DL if r[1] == "UNFIT"]
        else: DL, R = G.fit_class(d, TM, VM, verbose=True)
        allDL[cls] = DL; tot_rules += len(DL); stuck += len(R)
        if len(R): print("   STUCK on %d training points" % len(R))
        sel = [i for i in range(len(d.M)) if d.M[i] in HM]
        which, ok = G.apply(DL, d, sel)
        nb = int((~ok).sum()); bad += nb; npts += len(sel)
        if nb:
            for t in np.nonzero(~ok)[0][:5]:
                i = sel[t]; print("   held-out miss n %d a %d J %d rule %d" % (d.n[i], d.a[i], d.J[i], which[t]))
        for j, (cond, mdl) in enumerate(DL): print("   [%d] %s -> %s" % (j, G.showcond(cond), G.show(mdl)))
    print("SUMMARY rules %d, training points left uncovered %d, held-out blocks %d, held-out misses %d | %.1fs, %.0f MB"
          % (tot_rules, stuck, npts, bad, time.process_time() - t0, resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 2**20))
    pickle.dump(allDL, open(out, "wb"))
