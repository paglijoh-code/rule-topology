"""T269 fit + wobble. nice .venv/bin/python -I m11/t269_g4_R2/fit.py n A B lam [a0]"""
import sys, os, numpy as np
H = os.path.dirname(os.path.abspath(__file__))
n=int(sys.argv[1]); A=int(sys.argv[2]); B=float(sys.argv[3]); lam=float(sys.argv[4]); a0=int(sys.argv[5]) if len(sys.argv)>5 else 2000
q=n+4
pre=np.load(os.path.join(H, "pre%d_%d.npy"%(n,A))).astype(np.float64); N=len(pre); M=np.maximum.accumulate(pre)
pred=2*B*B/lam
for a1 in (a0,10*a0):
    a=np.unique(np.geomspace(a1,N-1,400).astype(int))
    X=np.c_[np.sqrt(a),np.ones(len(a)),a**-.5]; al,be,ga=np.linalg.lstsq(X,M[a],rcond=None)[0]
    y=M[a]**2/a; X3=np.c_[np.ones(len(a)),a**-.5,1/a]; C3=np.linalg.lstsq(X3,y,rcond=None)[0][0]
    print("fit a>=%d: alpha^2=%.3f (alpha=%.4f beta=%.2f gamma=%.1f)  C3=%.3f  pred 2B^2/lam=%.3f  rel %+.2f%%  [alpha*sqrt(lam/2)/B=%.4f]"%(a1,al*al,al,be,ga,C3,pred,100*(al*al/pred-1),al*np.sqrt(lam/2)/B))
for a in (1000,3000,10000,N//4,N//2,N-1):
    print("a",a,"M",int(M[a]),"M^2/a %.2f"%(M[a]**2/a))
# wobble per round using starts
st=np.load(os.path.join(H, "starts%d.npy"%n))
print("wobble M-Bk per round (k relative to round idx), min/max over rows of round:")
lo=[];hi=[]
for k in range(1,len(st)-1):
    s,e=st[k],st[k+1]; d=M[s:e]-B*k; lo.append(d.min()); hi.append(d.max())
lo=np.array(lo);hi=np.array(hi)
print("rounds 1..%d: min over rounds %.1f max %.1f ; distinct (min,max) pairs: %s"%(len(lo),lo.min(),hi.max(),sorted(set(zip(lo.tolist(),hi.tolist())))[:8]))
