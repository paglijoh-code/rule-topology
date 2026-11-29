#!/usr/bin/env python3
"""nv275.py : T275 non-vacuity check of Theorem W (T274) on named walls.
Run from the repo root:  nice .venv/bin/python -I m11/t275_refW/nv275.py S1 n [A D LamQ]
   e.g.  nice .venv/bin/python -I m11/t275_refW/nv275.py 1,2,11,12 11 110000 7000 2
Reuses m11/t81_as/asim.py (read only) for the (NF) census, the machine-map determinism and the record-class recurrence,
and computes on the same table (prod.path cached, one table per process):
 - (BD_E) proxy: max of Mb - E per quarter, E = max of mu over the m strip rows (as bd.py);
 - counters in use per late row (gap_hist from asim: number of long runs) -> N - 1;
 - machine recipe: over one super-round of kL records (k from asim REC, L from the EQ test), the gain of Mb must equal
   Q * dt_sum (B = Q G), and the lag-kL second difference Theta of record rows must be constant; then
   2 (Q dt)^2 / Theta is the Theorem W constant, compared with gen.py's 2 B_L^2 / c_L and with the T260/T269 value.
Prints one JSON line."""
import sys, os, json, time
from fractions import Fraction
H = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(H, "..", "t81_as"))
import asim
import prod
_cache = {}
_orig = prod.path
def _path(*a, **k):
    pp = _orig(*a, **k); _cache["pp"] = pp; return pp
prod.path = _path; asim.prod.path = _path

def main():
    S = [int(x) for x in sys.argv[1].split(",")]; n = int(sys.argv[2]); r = [int(x) for x in sys.argv[3:]]
    A, D, LamQ = (r + [110000, 7000, 2][len(r):])
    t0 = time.process_time()
    o = asim.run(S, n, A, D, LamQ)
    pp = _cache["pp"]; mu = pp["mu"]; m = pp["m"]; aF = pp["aF"]; Acut = o.get("Acut")
    out = dict(S1=S, n=n, A=A, D=D, Q=o.get("Q"), Qcov=o.get("Qcov"), Lam=o.get("Lam"), Acut=Acut,
               classes=o.get("classes"), new_per_quarter=o.get("new_per_quarter"),
               conflicts_by_cap=o.get("conflicts_by_cap"), dt_conflicts=o.get("dt_conflicts"),
               longruns_hist_last_half=o.get("gap_hist_last_half"), eq=o.get("eq"), rec=o.get("rec"))
    if Acut is None: print(json.dumps(out)); return
    # (BD_E) proxy
    Mb = None; rows = []
    for a in range(aF, Acut):
        Mb = mu[a] if Mb is None else max(Mb, mu[a])
        E = max(mu[max(aF, a - m + 1):a + 1]); rows.append((a, Mb, Mb - E, Mb - mu[a]))
    kq = len(rows) // 4
    out["BDE_strip_q"] = [int(max(x[2] for x in rows[j * kq:(j + 1) * kq])) for j in range(4)]
    out["BD_row_q"] = [int(max(x[3] for x in rows[j * kq:(j + 1) * kq])) for j in range(4)]
    Mbar = {x[0]: x[1] for x in rows}
    out["Mb_at"] = {str(a): int(Mbar[a]) for a in (99999,) if a in Mbar}
    # machine recipe at the super-round level
    eq = o.get("eq"); rec = o.get("rec") or {}
    if eq and rec.get("k"):
        recs = []; best = 0
        for a in range(aF, Acut):
            if mu[a] > best:
                if a > aF: recs.append((a, int(mu[a] - best)))
                best = mu[a]
        L = eq["L"]; k = rec["k"]; kL = k * L; ar = [x[0] for x in recs]; i0 = max(eq["i0"], len(recs) // 2)
        th = sorted(set(ar[i + 2 * kL] - 2 * ar[i + kL] + ar[i] for i in range(i0, len(ar) - 2 * kL)))
        gain = sorted(set(int(Mbar[ar[i + kL]] - Mbar[ar[i]]) for i in range(i0, len(ar) - kL)))
        Q = o["Q"]; dts = rec.get("dt_sum") or []
        out["super"] = dict(kL=kL, Theta=th, Mb_gain=gain, Q_times_dt=[Q * d for d in dts])
        if len(th) == 1 and len(gain) == 1:
            out["const_machine"] = str(Fraction(2 * gain[0] ** 2, th[0]))
            if len(dts) == 1: out["const_QG"] = str(Fraction(2 * (Q * dts[0]) ** 2, th[0]))
    out["cpu"] = round(time.process_time() - t0, 1)
    print(json.dumps(out), flush=True)

if __name__ == "__main__":
    main()
