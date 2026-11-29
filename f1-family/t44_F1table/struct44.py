"""struct44.py NLIST K : [computed] for each n, every block (a, J) of the true table with a >= a_irr(n) and a < r_K (T32 record
row of round K), J < (K+6)N, is a gap-4 comb C(m) or a gap-7 comb D(m) = {1<=r<=m, r=m (3)} u {r>=m+7, r=m+1 (3)};
prints the last row with a block of neither kind, compared with n^2 - 2n - 8, and the counts of gap-7 blocks.
Run: nice .venv/bin/python -I m11/t44_F1table/struct44.py 11,17,23,29,35 6"""
import sys, time; sys.path.insert(0, "m11/t44_F1table"); from lab44 import *
ns = [int(x) for x in sys.argv[1].split(",")]; K = int(sys.argv[2])
for n in ns:
    t = time.time(); N, h, p, c = par(n); A = rk(n, K); D = p*(K+6)
    R = table(n, A, D); lab, gap, B = labels2(R, n); del R
    rows = np.nonzero((gap == 0).any(axis=1))[0]; last = int(rows[-1]) if len(rows) else -1
    print("n %d rows < %d (round %d), blocks < %d: last row with a non-(gap 4/7) block = %d; n^2-2n-8 = %d; gap-7 blocks after it: %d; %.0fs"
          % (n, A, K, lab.shape[1], last, n*n-2*n-8, int((gap[last+1:] == 7).sum()), time.time()-t), flush=True)
