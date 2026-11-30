import sys, os, numpy as np
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(H, "..", "t257_fable_g4")); from g4tab import *
n = int(sys.argv[1]); q = n + 4; p = n*(n+1)//2
A = int(1.5*n*n) + 4*q; A = (A//q+1)*q
D0 = (int(1.3*n*(A**0.5)*3)//p + 2)*p; D = D0 + 2*p
X = xcells(G4(n), n, A, D); B = X[:, D0:D0+p]
print("n",n,"A",A,"D0",D0,"p-periodic window:", (X[:,D0:D0+p]==X[:,D0+p:D0+2*p]).all())
bad = np.nonzero((B[:-q]!=B[q:]).any(1))[0]
ast = int(bad.max())+1 if len(bad) else 0
print("a*",ast,"a*/n^2 %.4f"%(ast/n/n),"a* mod q",ast%q,"nbad",len(bad),"first bad",int(bad.min()))
# per-slab: slab k = rows kq..kq+q-1 ; differing rows vs next slab
nsl = A//q
for k in range(nsl-1):
    d = np.nonzero((B[k*q:(k+1)*q]!=B[(k+1)*q:(k+2)*q]).any(1))[0]
    if len(d): print("slab",k,"rows differ from slab k+1 at i=",d.tolist())
# distinct slabs
seen={}
for k in range(nsl):
    seen.setdefault(B[k*q:(k+1)*q].tobytes(),[]).append(k)
print("distinct slabs",len(seen),[v if len(v)<4 else (v[0],'..',v[-1],len(v)) for v in seen.values()])
# cell counts per row (top rows)
print("cells/row for rows 0..3q", B[:3*q].sum(1).tolist())
