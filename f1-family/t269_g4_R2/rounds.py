"""T269 round analysis. nice .venv/bin/python -I m11/t269_g4_R2/rounds.py n A [gapthr]"""
import sys, os, numpy as np
H = os.path.dirname(os.path.abspath(__file__))
n=int(sys.argv[1]); A=int(sys.argv[2]); q=n+4; p=n*(n+1)//2
pre=np.load(os.path.join(H, "pre%d_%d.npy"%(n,A))).astype(np.int64); N=len(pre)
M=np.maximum.accumulate(pre)
rec=np.flatnonzero(np.diff(M,prepend=-1)>0); inc=np.diff(M[rec],prepend=0)
print("n",n,"q",q,"p",p,"N",N,"maxM",M[-1],"M^2/a at N-1: %.2f"%(M[-1]**2/(N-1)),"pred 2B^2/lam guess n^2(n+1)/q = %.2f"%(n*n*(n+1)/q))
print("record increments distinct:",sorted(set(inc.tolist()))[:12])
gaps=np.diff(rec)
print("record gap histogram:",dict(zip(*[x.tolist() for x in np.unique(gaps,return_counts=True)])) if len(set(gaps))<40 else "many")
thr=int(sys.argv[3]) if len(sys.argv)>3 else 3*q
# split into bursts at gaps > thr
cut=np.flatnonzero(gaps>thr)+1
bursts=np.split(np.arange(len(rec)),cut)
st=np.array([rec[b[0]] for b in bursts]); en=np.array([rec[b[-1]] for b in bursts])
nrec=np.array([len(b) for b in bursts]); dM=np.array([M[rec[b[-1]]]-M[rec[b[0]]]+inc[b[0]] for b in bursts])
print("rounds found",len(st))
ln=np.diff(st); d2=np.diff(ln)
print("k start len nrec burstspan dM(sum inc) M_start M_end")
for k in range(len(st)):
    if k<12 or k>=len(st)-6 or k%max(1,len(st)//15)==0:
        print(k,st[k],ln[k] if k<len(ln) else "-",nrec[k],en[k]-st[k],dM[k],M[st[k]-1] if st[k]>0 else 0,M[en[k]])
print("lengths second diffs (lam candidates) distinct:",dict(zip(*[x.tolist() for x in np.unique(d2,return_counts=True)])))
print("lengths mod q distinct:",sorted(set((ln%q).tolist())))
print("dM distinct (B):",dict(zip(*[x.tolist() for x in np.unique(dM,return_counts=True)])))
print("nrec distinct:",dict(zip(*[x.tolist() for x in np.unique(nrec,return_counts=True)])))
# residue tests
for m in (2,3,4):
    print("len second-diff by k mod",m,[sorted(set(d2[r::m].tolist()))[:6] for r in range(m)])
    print("dM by k mod",m,[sorted(set(dM[r::m].tolist()))[:6] for r in range(m)])
np.save(os.path.join(H, "starts%d.npy"%n),st)
