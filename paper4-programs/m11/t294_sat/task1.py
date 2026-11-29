"""task1.py phase T wlo whi [limit]: exact SH_{w,T}: per width, count classes NONE (UNSAT) / SAT / UNDECIDED. One JSON line per w."""
import sys, os, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import dpll
name, T, wlo, whi = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
lim = int(sys.argv[5]) if len(sys.argv) > 5 else 300000
pat, a0, tau, classes = dpll.load(name)
for w in range(wlo, whi + 1):
    t0 = time.time(); c = {"UNSAT": 0, "SAT": 0, "UNDECIDED": 0}; sat = []
    for (t, b) in classes:
        nv, cl = dpll.band_query(pat, a0, tau, t, b, w, T)
        r = dpll.solve(nv, cl, lim)[0]; c[r] += 1
        if r == "SAT": sat.append((t, b))
    print(json.dumps({"phase": name, "T": T, "w": w, "ncls": len(classes), "none": c["UNSAT"], "sat": c["SAT"], "undec": c["UNDECIDED"],
                      "sat_cls": sat[:3], "s": round(time.time() - t0, 1)}), flush=True)
