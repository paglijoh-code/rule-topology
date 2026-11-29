import sys; sys.path.insert(0, "m11/t44_F1table"); from lab44 import *
from collections import Counter
n = int(sys.argv[1]); N, h, p, c = par(n); A = n*n; D = n*(3*n)
R = table(n, A, D)
def desc(rs):
    if not rs: return "{}"
    gaps = [b - a for a, b in zip(rs, rs[1:])]
    return "%d:%s" % (rs[0], "".join("." if g == 3 else str(g) for g in gaps))
cnt = Counter(); kinds = Counter()
for a in range(A):
    for J in range(D // n):
        rs = [r for r in range(1, n) if R[a, J*n + r]]
        gs = [b - x for x, b in zip(rs, rs[1:])]
        big = tuple(g for g in gs if g != 3)
        kinds[big] += 1
print("gap multisets (non-3 gaps, in order) over rows < n^2, blocks < 3n:")
for k, v in kinds.most_common(40): print(v, k)
