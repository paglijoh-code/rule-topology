import sys; sys.path.insert(0, "m11/t44_F1table"); from lab44 import *
n = int(sys.argv[1]); K = int(sys.argv[2]); N, h, p, c = par(n)
A = rk(n, K); D = p*(K+6)
R = table(n, A, D); lab, B = labels(R, n)
a0 = rk(n, 1); nc = (lab == 99); nc[:a0] = False
from collections import Counter
cnt = Counter(B[nc].tolist())
for code, k in sorted(cnt.items(), key=lambda x: -x[1]):
    rs = [r for r in range(n) if code >> r & 1]
    print(k, rs)
