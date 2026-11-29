import sys; sys.path.insert(0, "m11/t44_F1table"); from lab44 import *
n = int(sys.argv[1]); K = int(sys.argv[2]); N, h, p, c = par(n)
A = rk(n, K); D = p*(K+6)
R = table(n, A, D); lab, B = labels(R, n)
nc = (lab == 99)
print("n", n, "rows", A, "blocks", lab.shape[1], "non-comb blocks", int(nc.sum()), "of", lab.size)
for k in range(0, K):
    a0 = rk(n, k) if k >= 1 else 0; a1 = rk(n, k+1)
    if a0 < 0: a0 = 0
    sub = nc[max(a0,0):a1]
    print("round", k, "rows", a0, a1, "noncomb", int(sub.sum()), "distinct noncomb codes", len(set(B[max(a0,0):a1][sub].tolist())))
