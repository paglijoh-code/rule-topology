#!/usr/bin/env python3
"""gen.py : T57 record (jump) structure test. Uses m11/t37_product/prod.py (read only) for tables and mu.
Run from the repo root:
  nice .venv/bin/python -I m11/t57_converse/gen.py walls|negs i0 i1 [A D]  (appends to out_gen.jsonl / out_gen_negs.jsonl)
  nice .venv/bin/python -I m11/t57_converse/gen.py one 1,2,5,6,12 5 [A D]

Objects (CONVERSE.md s3). mu(a) exact preperiod of row a, Mb its running max from aF on. Jumps: the rows a_i where
Mb increases, with sizes s_i = Mb(a_i) - Mb(a_i - 1). Test EQ(L): on the tail i >= i0,
  (1) s_{i+L} = s_i, and (2) a_{i+2L} - 2 a_{i+L} + a_i = c_{i mod L}, one constant per residue,
and (3) c is the same for every residue (one Theta). EQ(L) is what an atlas with L jumps per generation forces
(record rows u_J = u_0 + J t_u + C(J,2) Theta exactly; a = (u - d)/2, d affine in J, so a has second difference Theta/2).
We report the least L <= Lmax for which (1)-(3) hold on the last fraction of the jumps (at least 3L+1 jumps),
the earliest i0 from which they hold, and the implied constant 4 B^2 / Theta' with B = sum of sizes over L jumps and
Theta' = 2 c (u-units). Exact integer arithmetic; no fitting."""
import sys, os, json, time
from fractions import Fraction
H = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(H, "..", "t37_product"))
import prod
C = prod.C


def jumps(S, n, A, D):
    pp = prod.path(S, n, A, D)
    mu, aF, Ac, m = pp["mu"], pp["aF"], pp["Ac"], pp["m"]
    if not pp["q"]:
        return None, pp
    Mb = None; J = []
    for a in range(aF, Ac):
        v = mu[a] if Mb is None else max(Mb, mu[a])
        if Mb is not None and v > Mb: J.append((a, v - Mb, v))
        Mb = v
        if Mb + 4 * pp["P"] + 400 >= D: pp["Acut"] = a; break
    return J, pp


def eq_test(J, L):
    """least i0 such that EQ(L) holds for all i >= i0 with i + 2L < len(J); None if the tail fails."""
    N = len(J)
    if N < 3 * L + 1 + L: return None
    a = [j[0] for j in J]; s = [j[1] for j in J]
    ok = [s[i + L] == s[i] for i in range(N - L)]
    c = [a[i + 2 * L] - 2 * a[i + L] + a[i] for i in range(N - 2 * L)]
    # walk back from the end while (1) and (2) hold and c is one constant
    cend = c[-1]; i = N - 2 * L - 1
    while i >= 0 and ok[i] and ok[i + L] and c[i] == cend: i -= 1
    i0 = i + 1
    held = N - 2 * L - i0               # number of i for which the identity was checked
    if held < L + 1 or cend <= 0: return None
    return dict(L=L, i0=i0, a_i0=a[i0], checked=held, gens_checked=round(held / L, 2), c=cend,
                B=sum(s[-L:]), const=str(Fraction(4 * sum(s[-L:]) ** 2, 2 * cend)),
                const_f=round(4 * sum(s[-L:]) ** 2 / (2 * cend), 3))


def run(S, n, A, D, Lmax=400):
    t0 = time.process_time()
    J, pp = jumps(S, n, A, D)
    o = dict(S1=sorted(S), n=n, A=A, D=D, q=pp["q"], aF=pp.get("aF"), P=pp.get("P"), Acut=pp.get("Acut"))
    if J is None: o["cls"] = "window"; return o
    o["n_jumps"] = len(J); o["Mb_end"] = J[-1][2] if J else 0
    o["M2_over_a"] = round(J[-1][2] ** 2 / J[-1][0], 3) if J else None
    best = None
    for L in range(1, min(Lmax, len(J) // 4) + 1):
        r = eq_test(J, L)
        if r: best = r; break
    o["eq"] = best
    # how many generations the window holds at the best L, else the lag that comes closest
    if not best:
        near = []
        for L in range(1, min(Lmax, len(J) // 4) + 1):
            N = len(J); a = [j[0] for j in J]; s = [j[1] for j in J]
            c = [a[i + 2 * L] - 2 * a[i + L] + a[i] for i in range(N - 2 * L)]
            sz = sum(1 for i in range(N - L) if s[i + L] == s[i]) / max(1, N - L)
            tail = c[len(c) // 2:]
            if tail:
                mc = max(set(tail), key=tail.count); near.append((round(tail.count(mc) / len(tail), 3), round(sz, 3), L, mc))
        near.sort(reverse=True); o["near"] = near[:3]
    o["jumps_tail"] = J[-12:]
    o["cpu"] = round(time.process_time() - t0, 1)
    return o


if __name__ == "__main__":
    g = sys.argv[1]
    if g == "one":
        S = [int(x) for x in sys.argv[2].split(",")]; n = int(sys.argv[3])
        A = int(sys.argv[4]) if len(sys.argv) > 4 else 24000; D = int(sys.argv[5]) if len(sys.argv) > 5 else 3000
        print(json.dumps(run(S, n, A, D)))
    else:
        i0, i1 = int(sys.argv[2]), int(sys.argv[3])
        A = int(sys.argv[4]) if len(sys.argv) > 4 else 24000; D = int(sys.argv[5]) if len(sys.argv) > 5 else 3000
        Lst = C.ff.walls() if g == "walls" else C.ff.negs()
        with open(os.path.join(H, "out_gen.jsonl" if g == "walls" else "out_gen_negs.jsonl"), "a") as f:
            for i in range(i0, i1):
                S, n = Lst[i][0], Lst[i][1]
                o = run(S, n, A, D); o["i"] = i
                f.write(json.dumps(o) + "\n"); f.flush()
                print(i, o["S1"], n, o.get("n_jumps"), o.get("eq") and (o["eq"]["L"], o["eq"]["gens_checked"], o["eq"]["const"]), o.get("near"), o["cpu"], flush=True)
