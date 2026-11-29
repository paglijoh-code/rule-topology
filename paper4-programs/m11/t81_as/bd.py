#!/usr/bin/env python3
"""bd.py : T81 check of (BD) sup(Mb - mu) < inf and of its strip form sup(Mb - E) < inf, E(a) = max of mu over the
m rows a-m+1..a.  Uses m11/t37_product/prod.py (read only) for mu.  Run from the repo root:
  nice .venv/bin/python -I m11/t81_as/bd.py walls|negs i0 i1 [A D]     (appends to out_bd_<g>.jsonl)
Per table: for each quarter of the rows aF..Acut, max of Mb - mu (row form) and max of Mb - E (strip form), and Mb
at the end of the quarter.  (BD) predicts the row-form maxima stay bounded while Mb grows; if only the strip form
is bounded, the row form grows with Mb."""
import sys, os, json, time
H = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(H, "..", "t37_product"))
import prod
C = prod.C

def run(S, n, A, D):
    t0 = time.process_time()
    pp = prod.path(S, n, A, D)
    o = dict(S1=sorted(S), n=n, A=A, D=D, q=pp["q"], P=pp.get("P"))
    if not pp["q"]: o["cls"] = "window"; return o
    mu, aF, Ac, m = pp["mu"], pp["aF"], pp["Ac"], pp["m"]
    Mb = None; rows = []
    for a in range(aF, Ac):
        Mb = mu[a] if Mb is None else max(Mb, mu[a])
        if Mb + 4 * pp["P"] + 400 >= D: break
        E = max(mu[max(aF, a - m + 1):a + 1])
        rows.append((Mb, Mb - mu[a], Mb - E))
    k = len(rows) // 4; o["rows"] = len(rows); o["m"] = m
    o["Mb_q"] = [rows[min(len(rows) - 1, (j + 1) * k)][0] for j in range(4)] if k else None
    o["row_q"] = [max(r[1] for r in rows[j * k:(j + 1) * k]) for j in range(4)] if k else None
    o["strip_q"] = [max(r[2] for r in rows[j * k:(j + 1) * k]) for j in range(4)] if k else None
    o["cpu"] = round(time.process_time() - t0, 1)
    return o

if __name__ == "__main__":
    g = sys.argv[1]; i0, i1 = int(sys.argv[2]), int(sys.argv[3])
    A = int(sys.argv[4]) if len(sys.argv) > 4 else 110000; D = int(sys.argv[5]) if len(sys.argv) > 5 else 7000
    Lst = C.ff.walls() if g == "walls" else C.ff.negs()
    with open(os.path.join(H, "out_bd_%s.jsonl" % g), "a") as f:
        for i in range(i0, i1):
            o = run(Lst[i][0], Lst[i][1], A, D); o["i"] = i
            f.write(json.dumps(o) + "\n"); f.flush()
            print(i, o["S1"], n if False else o["n"], o.get("rows"), "Mb", o.get("Mb_q"), "row", o.get("row_q"), "strip", o.get("strip_q"), o.get("cpu"), flush=True)
