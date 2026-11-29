#!/usr/bin/env python3
"""w2_275.py : T275 check of Corollary W2's inputs. For every LEAN row of m6/CERTIFIED.md, read alpha, beta, Delta, w0, c,
k0, T0 from lean/Cert/<id>/Round.lean or RoundDefs.lean (text only, Lean not run) and report alpha > 0, Delta > 0, first increment
alpha*k0 + beta > 0, and the constant 2 Delta^2 / alpha. Run from the repo root:
  nice .venv/bin/python -I m11/t275_refW/w2_275.py"""
import re, os
from fractions import Fraction
rows = [l.split("|") for l in open("m6/CERTIFIED.md") if l.startswith("| ")]
out = []
for r in rows:
    if len(r) < 6 or r[3].strip() != "LEAN": continue
    th = r[5].strip(); cid = th.split(".")[2]
    txt = "".join(open(os.path.join("lean", "Cert", cid, f)).read() for f in ("Round.lean", "RoundDefs.lean")
                  if os.path.exists(os.path.join("lean", "Cert", cid, f)))
    v = {}
    for k in ("α", "β", "Δ", "w0", "c", "k0", "T0", "π", "R"):
        m = re.search(r"^\s*%s := (\d+)" % re.escape(k), txt, re.M); v[k] = int(m.group(1)) if m else None
    ok = v["α"] and v["Δ"] and (v["α"] * v["k0"] + v["β"]) > 0
    out.append((cid, v, ok, Fraction(2 * v["Δ"] ** 2, v["α"]) if v["α"] else None))
for cid, v, ok, C in out:
    print("%-58s a=%-5s b=%-6s D=%-5s w0=%-6s c=%-5s k0=%-4s ok=%s  2D^2/a=%s (%.3f)" % (cid, v["α"], v["β"], v["Δ"], v["w0"], v["c"], v["k0"], bool(ok), C, float(C)))
print("LEAN rows:", len(out), " all alpha>0, Delta>0, first increment>0:", all(o[2] for o in out))
