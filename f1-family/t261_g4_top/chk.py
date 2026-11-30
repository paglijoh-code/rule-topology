import sys, os, numpy as np
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(H, "..", "t257_fable_g4")); from g4tab import *
n=int(sys.argv[1]); mult=int(sys.argv[2]); q=n+4; p=n*(n+1)//2
A=(int(1.5*n*n)//q+5)*q
D0=(int(1.3*n*(A**0.5)*3)//p+2+mult)*p; D=D0+2*p
X=xcells(G4(n),n,A,D); B=X[:,D0:D0+p]
bad=np.nonzero((B[:-q]!=B[q:]).any(1))[0]
print(n,"extra",mult,"a*",int(bad.max())+1)
# last 3 bad slabs: which rows, cell counts
last=int(bad.max())//q
for k in range(last-3,last+1): print("slab",k,"cells",B[k*q:(k+1)*q].sum(1).tolist())
