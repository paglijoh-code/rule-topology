#!/usr/bin/env python3
"""itin.py : T103, coarse itinerary test (a proxy for (PI)). Johnny Paglino.
Run from the repo root:  nice .venv/bin/python -I m11/t103_multi/itin.py 6 33 36 40   > out_itin.txt
Reads out_multi_<i>.jsonl (field itin = [nu, first row, length] per segment; nu = number of clean runs >= W).
The first and last segments are dropped (cut by the window). Printed per wall:
 - the itinerary as nu:length pairs;
 - whether the nu-word is periodic on the whole window;
 - its maximal locally periodic stretches: for each start j, the least p <= 60 and the longest stretch [j, j+len)
   on which w[x] = w[x+p]; stretches of at least 4 periods are listed greedily from the left. In each stretch:
   for the lag P = k*p (k <= 40, at least 3 lags in the stretch) with the best score, zero2 = number of x with
   d[x+2P] - 2d[x+P] + d[x] = 0 (durations affine at lag P), out of the number tested;
   slopes = the distinct lag-P first differences d[x+P] - d[x] with their counts.
(PI) with conservative loops predicts: finitely many stretches (word changes), and inside each, durations affine
at the lag of the stretch."""
import sys, os, json
from collections import Counter
H = os.path.dirname(os.path.abspath(__file__))
for i in sys.argv[1:]:
    o = json.loads(open(os.path.join(H, "out_multi_%s.jsonl" % i)).read())
    it = o["itin"][1:-1]; w = [x[0] for x in it]; d = [x[2] for x in it]; n = len(w)
    print("wall %s S1=%s n=%d Q=%d W=%d segments=%d rows %d..%d" % (i, o["S1"], o["n"], o["Q"], o["W"], n, it[0][1], it[-1][1] + it[-1][2]))
    print("  itinerary:", " ".join("%d:%d" % (a, b) for a, b in zip(w, d)))
    p = next((p for p in range(1, n // 2 + 1) if all(w[j] == w[j + p] for j in range(n - p))), None)
    print("  word periodic on the whole window: %s" % ("yes, p=%d" % p if p else "no"))
    j = 0
    while j < n - 8:
        best = None
        for p in range(1, 61):
            k = j
            while k + p < n and w[k] == w[k + p]: k += 1
            ln = k + p - j
            if ln >= 4 * p and (best is None or ln > best[1] + p): best = (p, ln)
        if best is None: j += 1; continue
        p, ln = best
        best2 = None
        for k in range(1, 41):
            P = k * p; xs = range(j, j + ln - 2 * P)
            if len(xs) < P: break
            z = sum(1 for x in xs if d[x + 2 * P] - 2 * d[x + P] + d[x] == 0)
            if best2 is None or z / len(xs) > best2[1] / best2[2] + 1e-9: best2 = (P, z, len(xs))
        if best2 is None: best2 = (p, 0, 0)
        P = best2[0]
        sl = Counter(d[x + P] - d[x] for x in range(j, j + ln - P))
        print("  stretch rows %d..%d: word period p=%d (%s), %d segments; best duration lag P=%d: zero2 %d/%d; lag-P slopes %s" % (
            it[j][1], it[j + ln - 1][1], p, "".join(map(str, w[j:j + p])), ln, P, best2[1], best2[2], dict(sl.most_common(8))))
        j += ln
    print()
