"""task2.py phase k wlo whi [limit]: time-periodic band solutions of period p = k*tau (P margins 2m both sides, != P
in the band). Per width: counts over all alignment classes; every hit is model-checked (bulk rule, independent code)
and saved as hits/hit_<phase>_w<w>_p<p>_t<t>_b<b>.txt (rows = time, chars = columns b0-2m .. b1+2m)."""
import sys, os, json, time
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H)
import numpy as np
import dpll
name, k, wlo, whi = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
lim = int(sys.argv[5]) if len(sys.argv) > 5 else 300000
pat, a0, tau, classes = dpll.load(name); p = k * tau
os.makedirs(os.path.join(H, "hits"), exist_ok=True)
sampled = False                                           # after a width where every class hits, test only 4 classes per width
for w in range(wlo, whi + 1):
    t0 = time.time(); c = {"UNSAT": 0, "SAT": 0, "UNDECIDED": 0}; hits = []; nhit = 0
    for (t, b) in (classes[:4] if sampled else classes):
        nv, cl, P = dpll.periodic_query(pat, a0, tau, t, b, w, p)
        r, model = dpll.solve(nv, cl, lim); c[r] += 1
        if r == "SAT":
            nhit += 1
            if len(hits) >= 2: continue                       # save and model-check only the first 2 hits per width
            bad = dpll.check_periodic(model, P, w, p, t, b, pat, tau)
            W = len(model) // p
            X = np.array([ch == '1' for ch in model], dtype=np.int8).reshape(p, W)
            nz = np.flatnonzero((X != P).any(axis=0)); hits.append((t, b, bad, int(nz[0]) - 2 * dpll.m, int(nz[-1]) - 2 * dpll.m))
            with open(os.path.join(H, "hits", "hit_%s_w%d_p%d_t%d_b%d.txt" % (name, w, p, t, b)), "w") as f:
                f.write("# phase %s w %d p %d t %d b %d ; abs column of char 0 = %d (= 3000+b-2m); row r is table row a0+t+r mod tau, a0=%d; rule violations %d\n"
                        % (name, w, p, t, b, 3000 + b - 24, a0, bad))
                for r_ in range(p): f.write(model[r_ * W:(r_ + 1) * W] + "\n")
    if c["SAT"] == len(classes): sampled = True
    print(json.dumps({"phase": name, "p": p, "w": w, "ncls": 4 if sampled else len(classes), "sampled": sampled, "none": c["UNSAT"], "hit": c["SAT"], "undec": c["UNDECIDED"],
                      "hits(t,b,viol,first_nonP_col_in_band,last)": hits, "s": round(time.time() - t0, 1)}), flush=True)
