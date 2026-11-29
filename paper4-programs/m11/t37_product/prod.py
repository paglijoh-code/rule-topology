#!/usr/bin/env python3
"""prod.py : T37 library + census run. Product path (tail state x edge word) of a table and its analysis.
Run from the repo root:  nice .venv/bin/python -I m11/t37_product/prod.py walls|negs i0 i1 [A D W]
                         nice .venv/bin/python -I m11/t37_product/prod.py one 1,2,5,6,12 5 [A D W]
Appends to out_<grp>.jsonl. Uses m11/t28_corner/corner.py (tails) and m11/t26_farfield/ff.py (tables), read only.
Definitions (PRODUCT.md s1): mu(a) exact preperiod of row a; eps_a = (mu mod P, the W cells left of mu);
s_a = (tail id, eps_a); step weight mu(a+1)-mu(a); quiet row: s_{a+q} = s_a and mu(a+q) = mu(a)."""
import sys, os, json, time
import numpy as np
H = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(H, "..", "t28_corner"))
import corner as C

def exact_mu(R, T, e0):
    mu = []
    for a in range(len(T)):
        pi, b = T[a]; x = np.frombuffer(b, dtype=np.uint8).astype(bool); z = e0[a]
        if z == 0: mu.append(0); continue
        d = np.arange(z); neq = np.nonzero(R[a, :z] != x[d % pi])[0]
        mu.append(int(neq[-1]) + 1 if len(neq) else 0)
    return mu

def find_q(T, m):
    Ac = len(T)
    for qq in range(1, Ac // 4 + 1):
        a0 = Ac - qq
        while a0 > 0 and T[a0 - 1] == T[a0 - 1 + qq]: a0 -= 1
        if a0 <= Ac - 4 * qq and a0 + m + qq <= Ac: return qq, a0
    return None, None

def path(S, n, A=3000, D=3000, W=None, R=None):
    S = sorted(S); m = S[-1]; W = W or 3 * m
    if R is None: R = C.ff.table(S, n, A, D)
    T, e0, K = C.tails(R, S, n); Ac = len(T); mu = exact_mu(R, T, e0)
    q, aF = find_q(T, m)
    P = C.lcm(n, *[t[0] for t in T[(aF or 0):]]) if Ac else n
    ids = {}; tid = [ids.setdefault(t, len(ids)) for t in T]
    st = [(tid[a], mu[a] % P, R[a, max(0, mu[a] - W):mu[a]].tobytes()) for a in range(Ac)]
    return dict(S=S, n=n, m=m, W=W, R=R, T=T, e0=e0, mu=mu, q=q, aF=aF, P=P, tid=tid, st=st, Ac=Ac, A=A, D=D)

def analyse(pp):
    o = {"S1": pp["S"], "n": pp["n"], "m": pp["m"], "W": pp["W"], "A": pp["A"], "D": pp["D"], "Acert": pp["Ac"],
         "q": pp["q"], "aF": pp["aF"], "P": pp["P"]}
    Ac, q, aF, m, mu, st = pp["Ac"], pp["q"], pp["aF"], pp["m"], pp["mu"], pp["st"]
    o["mu_end"] = max(mu[-max(1, (q or 1)):]) if Ac else None; o["mu_max"] = max(mu) if Ac else None
    if not q: o["cls"] = "window"; return o
    lo = aF + m; N = Ac - q
    # state census
    sid = {}; first = []
    for a in range(lo, Ac):
        if st[a] not in sid: sid[st[a]] = len(sid); first.append(a)
    o["n_states"] = len(sid); cut = lo + 2 * (Ac - lo) // 3
    o["new_last_third"] = sum(1 for a in first if a >= cut); o["last_new_state_row"] = first[-1]
    o["n_edge_words"] = len(set(s[1:] for s in st[lo:])); o["n_tails"] = len(set(s[0] for s in st[lo:]))
    suc = {}
    for a in range(lo, Ac - 1): suc.setdefault(st[a], set()).add((st[a + 1], mu[a + 1] - mu[a]))
    o["n_branch_states"] = sum(1 for v in suc.values() if len(v) > 1)
    o["n_edges"] = sum(len(v) for v in suc.values())
    for g in (2, m):                           # g-gram states (strip of g rows with relative offsets)
        gs = {a: tuple(st[a - g + 1:a + 1]) + tuple(mu[a - i] - mu[a] for i in range(1, g)) for a in range(lo + g, Ac)}
        sg = {}
        for a in range(lo + g, Ac - 1): sg.setdefault(gs[a], set()).add(gs[a + 1])
        o["gram%s" % ("m" if g == m else g)] = [len(sg), sum(1 for v in sg.values() if len(v) > 1)]
    # where the 1-gram branching happens: in quiet rows (exit of the rest loop) or inside excursions
    # quiet rows and runs
    quiet = [st[a] == st[a + q] and mu[a] == mu[a + q] for a in range(lo, N)]
    runs = []; a = 0
    while a < len(quiet):
        b = a
        while b < len(quiet) and quiet[b] == quiet[a]: b += 1
        runs.append([quiet[a], lo + a, lo + b]); a = b
    # merge quiet runs shorter than q into excursions
    mr = []
    for r in runs:
        if r[0] and r[2] - r[1] < q and r[2] < N: r = [False, r[1], r[2]]
        if mr and mr[-1][0] == r[0]: mr[-1][2] = r[2]
        else: mr.append(list(r))
    o["quiet_frac"] = round(sum(r[2] - r[1] for r in mr if r[0]) / max(1, len(quiet)), 4)
    lev = lambda a0: max(mu[a0:a0 + q])
    ex = []                                   # excursions flanked by quiet runs: (start, end, jump)
    for i, r in enumerate(mr):
        if not r[0] and 0 < i < len(mr) - 1: ex.append((r[1], r[2], lev(mr[i + 1][1]) - lev(mr[i - 1][1])))
    o["n_exc"] = len(ex); o["exc_jumps_last"] = [e[2] for e in ex[-12:]]; o["exc_len_last"] = [e[1] - e[0] for e in ex[-12:]]
    o["exc_len_max_late"] = max([e[1] - e[0] for e in ex[len(ex) // 2:]], default=None)
    o["neg_jumps"] = sum(1 for e in ex if e[2] < 0); o["zero_jumps"] = sum(1 for e in ex if e[2] == 0)
    qr = [r for r in mr if r[0]]
    o["quiet_runs_last"] = [r[2] - r[1] for r in qr[-8:]]
    o["ends_quiet"] = bool(mr and mr[-1][0]); o["last_run"] = (mr[-1][2] - mr[-1][1]) if mr else 0
    # cycle of r excursions with arithmetic growth: B, Theta
    o["r"] = o["B"] = o["Theta"] = None
    for trim in range(3):                      # the last excursions may be cut by the window end
        J = [e[2] for e in ex][:len(ex) - trim]; st0 = [e[0] for e in ex][:len(ex) - trim]
        for r in range(1, 13):
            if len(J) < 3 * r + 1: break
            if J[-3 * r:-2 * r] != J[-2 * r:-r] or J[-2 * r:-r] != J[-r:]: continue
            c = [st0[-1 - k * r] for k in range(4)][::-1]; Dd = [c[i + 1] - c[i] for i in range(3)]
            if Dd[2] - Dd[1] == Dd[1] - Dd[0]:
                o["r"] = r; o["B"] = sum(J[-r:]); o["Theta"] = 2 * (Dd[1] - Dd[0]); o["cyc_rows"] = Dd; o["trim"] = trim; break
        if o["r"]: break
    # eventually periodic with drift (linear signature): s_{a+r} = s_a, mu(a+r) - mu(a) = w > 0 on the last third
    o["drift"] = None
    for r in range(1, min(40 * q, (Ac - cut) // 3) + 1):
        if r % q: continue
        w = mu[Ac - 1] - mu[Ac - 1 - r]
        if all(st[a] == st[a - r] and mu[a] - mu[a - r] == w for a in range(cut + r, Ac)): o["drift"] = [r, w]; break
    # classifier (window): see PRODUCT.md s5
    pos = [e for e in ex if e[2] > 0 and e[0] >= lo + (Ac - lo) // 4]
    gaps = [pos[i + 1][0] - pos[i][0] for i in range(len(pos) - 1)]
    prev = max(gaps) if gaps else 0
    if o["drift"] and o["drift"][1] > 0: cls = "linear"
    elif o["drift"] and o["drift"][1] == 0: cls = "bounded"
    elif o["ends_quiet"] and (not pos or o["last_run"] > 2 * prev + 4 * q) and o["last_run"] >= (Ac - lo) // 3: cls = "bounded"
    elif o["B"] and o["Theta"] is not None and o["B"] > 0 and o["Theta"] > 0: cls = "wall"
    elif o["B"] and o["Theta"] == 0 and o["B"] > 0: cls = "linear"
    elif len(pos) >= 4 and sum(gaps[-2:]) > sum(gaps[:2]): cls = "wall?"
    else: cls = "undecided"
    o["cls"] = cls
    aa = Ac - 1; o["M2_over_a"] = round(max(mu[aa - q:aa + 1]) ** 2 / aa, 3)
    if o["B"] and o["Theta"]: o["pred_const"] = round(4 * o["B"] ** 2 / o["Theta"], 3)
    o["exc_all"] = [[e[0], e[1] - e[0], e[2]] for e in ex][-60:]
    return o

if __name__ == "__main__":
    grp = sys.argv[1]
    if grp == "one":
        S = [int(x) for x in sys.argv[2].split(",")]; n = int(sys.argv[3]); ar = [int(x) for x in sys.argv[4:]]
        pp = path(S, n, *(ar[:2] or [3000, 3000]), W=(ar[2] if len(ar) > 2 else None)); print(json.dumps(analyse(pp))); sys.exit()
    i0, i1 = int(sys.argv[2]), int(sys.argv[3]); ar = [int(x) for x in sys.argv[4:]]
    A, D = (ar[:2] or [3000, 3000]); W = ar[2] if len(ar) > 2 else None
    L = C.ff.walls() if grp == "walls" else C.ff.negs(); t0 = time.process_time()
    with open(os.path.join(H, "out_%s.jsonl" % grp), "a") as f:
        for i in range(i0, min(i1, len(L))):
            S, n = L[i]; t1 = time.process_time(); o = analyse(path(S, n, A, D, W)); o["i"] = i; o["cpu"] = round(time.process_time() - t1, 1)
            f.write(json.dumps(o) + "\n"); f.flush()
            print(i, o["S1"], n, o["cls"], {k: o[k] for k in ("Acert", "q", "aF", "n_states", "new_last_third", "n_exc", "exc_jumps_last", "quiet_runs_last", "r", "B", "Theta", "drift", "M2_over_a") if k in o}, o["cpu"], flush=True)
            if time.process_time() - t0 > 80: print("STOP next", i + 1); break
