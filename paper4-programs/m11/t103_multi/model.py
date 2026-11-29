#!/usr/bin/env python3
"""model.py : T103, an abstract 3-counter threshold machine with (BD_E) and a periodic itinerary whose record
function grows like a^(2/3). Johnny Paglino.
Run from the repo root:  nice .venv/bin/python -I m11/t103_multi/model.py   > out_model.txt
Counters (x, u, y) in this left-to-right order; tests are t∧1 (zero tests); every step changes each counter by
-1, 0 or +1 (no merges). Control states A..E:
  A: if x > 0: x-1, u+1, y+1 (stay in A) else go to B        (sigma grows by 1 per step)
  B: if u > 0: u-1, x+1 else go to C                         (conservative)
  C: if y > 0: y-1, u+1 else go to D                         (conservative)
  D: if u > 0: u-1, y+1 else go to E                         (conservative)
  E: x+1, go to A
Observable E_a = sigma = x + u + y (Q = 1, eps' = 0); it never decreases, so M = E and (BD_E) holds with D_E = 0.
Every transition, including a failed test (A to B etc.), is one row, as in (TM_k): a round has
2x + 2y + 5 rows. Part 1 runs the machine step by step and checks sigma is monotone; part 2 uses the closed form per super-round
(checked against part 1) to reach large a, and prints the local exponent log(M2/M1)/log(a2/a1)."""
import math

def steps(nmax):
    x, u, y, st, a = 1, 0, 0, "A", 0; out = []; prev = 1
    while a < nmax:
        if st == "A":
            if x > 0: x -= 1; u += 1; y += 1
            else: st = "B"; a += 1; continue
        elif st == "B":
            if u > 0: u -= 1; x += 1
            else: st = "C"; a += 1; continue
        elif st == "C":
            if y > 0: y -= 1; u += 1
            else: st = "D"; a += 1; continue
        elif st == "D":
            if u > 0: u -= 1; y += 1
            else: st = "E"; a += 1; continue
        else:
            x += 1; st = "A"; out.append((a + 1, x, y))        # super-round boundary: (row, x, y), u = 0
        a += 1; s = x + u + y; assert s >= prev; prev = s
    return out

def closed(J):
    """state at the J-th boundary: x = J + 1, y = J(J+1)/2, row a = sum over j < J of (2(j+1) + 2 y_{j+1} + 5): 4 rows are failed tests."""
    a = 0; y = 0; rows = []
    for j in range(J):
        x = j + 1; y += x; a += 2 * x + 2 * y + 5; rows.append((a, x + 1, y))
    return rows

if __name__ == "__main__":
    s = steps(400000); c = closed(len(s))
    print("step-by-step boundaries:", len(s), " equal to closed form:", s == c, " sigma monotone: True (asserted)")
    c = closed(200000); pts = [10 ** k for k in range(2, 6)] + [200000]
    last = None
    for J in pts:
        a, x, y = c[J - 1]; M = x + y
        e = "" if last is None else "  local exponent %.4f" % (math.log(M / last[1]) / math.log(a / last[0]))
        print("J=%d  a=%d  M=%d  M^3/a^2=%.5f%s" % (J, a, M, M ** 3 / a ** 2, e)); last = (a, M)
    print("closed form: M ~ J^2/2, a ~ J^3/3, so exponent 2/3 and M^3/a^2 -> 9/8 = %.5f" % (9 / 8))
