"""diag.py S n q p : which rows a have tail != fitted F (tail sampled on d in [D0, D0+2*lcm(p,n))), true table to U1."""
import sys, numpy as np
S=[int(x) for x in sys.argv[1].split(",")]; n=int(sys.argv[2]); q=int(sys.argv[3]); p=int(sys.argv[4]); U1=7000; D0=int(sys.argv[5]) if len(sys.argv)>5 else 1500
M=max(S); W=U1+2*M+2; dd=np.arange(W)
X=np.zeros((U1+1,W),bool)
for u in range(U1+1):
    bad=np.zeros(W,bool)
    for s in S:
        if u-s<0: continue
        pr=X[u-s]; bad[:W-s]|=pr[s:]; bad[s:]|=pr[:W-s]; bad[:s]|=pr[s:0:-1][:s]
    X[u]=((dd-u)%2==0)&(dd%n!=0)&(dd<=u)&~bad
L=int(np.lcm(p,n))*2
row=lambda a: np.array([X[2*a+d,d] for d in range(D0,D0+L)])
for qq in (q,2*q):
    B={r:row(1500+((r-1500)%qq)) for r in range(qq)}
    badrows=[a for a in range(0,2500) if not (row(a)==B[a%qq]).all()]
    print("q",qq,"rows a<2500 whose tail on d in [%d,%d) differs from the fit at a~1500: %d; last 10:"%(D0,D0+L,len(badrows)),badrows[-10:])
