"""T269: pre(a) of G4 to large A. nice .venv/bin/python -I m11/t269_g4_R2/gen.py n A D"""
import sys, os, time, numpy as np
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(H, "..", "t257_fable_g4")); from g4tab import *
n = int(sys.argv[1]); A = int(sys.argv[2]); D = int(sys.argv[3]); p = n*(n+1)//2
t=time.time()
X = xcells(G4(n), n, A, D + 2*p)
pre = np.zeros(A, np.int64)
for i in range(0, A, 2000):
    mm = X[i:i+2000, :D+p] != X[i:i+2000, p:D+2*p]
    pre[i:i+2000] = np.where(mm.any(1), D+p-np.argmax(mm[:, ::-1], 1), 0)
print("n",n,"A",A,"D",D,"sat rows",int((pre>=D).sum()),"maxpre",pre.max(),"secs %.1f"%(time.time()-t))
np.save(os.path.join(H, "pre%d_%d.npy"%(n,A)), pre.astype(np.int32))
