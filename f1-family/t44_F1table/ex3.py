import sys; sys.path.insert(0, "m11/t44_F1table"); from lab44 import *
n = int(sys.argv[1]); K = int(sys.argv[2]); N, h, p, c = par(n)
A = rk(n, K); D = p*(K+6)
R = table(n, A, D); lab, gap, B = labels2(R, n)
print("blocks neither gap-4 nor gap-7 comb, by round:")
for k in range(1, K):
    a0, a1 = rk(n, k), rk(n, k+1); print(" round", k, int((gap[a0:a1] == 0).sum()))
print(" rows < r_1:", int((gap[:rk(n,1)] == 0).sum()), "first row with none from there on:", max([a for a in range(A) if (gap[a]==0).any()] + [-1]) + 1)
