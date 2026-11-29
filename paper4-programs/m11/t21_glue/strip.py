"""strip.py S n q p [a1] : exact certificate of GLUE condition C6a (the F-strip), track 21. Same method as m9/farcert.py F2, own code.
Rows 0..a1-1 of the true table are certified eventually pi-periodic one by one (CONVERSE Thm 1.1: for d >= lo(a) =
max(M, max_s e0(a-s)-s) the row is a recurrence with pi-periodic forcing; M consecutive cells repeating pi later
give periodicity from there on, for ever). Then rows a1-M..a1-1 are compared with F over [0, e0+pi): output lam0 =
1 + last d with X != F, valid for ALL d. F(a,d)=B[a mod q, d mod p][n !| d], B read at a ~ 1000, d ~ 1200.
Run: nice .venv/bin/python -I m11/t21_glue/strip.py 1,2,5,6,12 5 7 10"""
import sys, numpy as np
S=[int(x) for x in sys.argv[1].split(",")]; n=int(sys.argv[2]); q=int(sys.argv[3]); p=int(sys.argv[4]); a1=int(sys.argv[5]) if len(sys.argv)>5 else 312; HS=int(sys.argv[6]) if len(sys.argv)>6 else 0  # HS: strip height (default M)
M=max(S); Wd=6000; U1=max(2*a1+Wd, 2*(1000+q)+1200+p)+2; W=U1+2*M+2; dd=np.arange(W)
X=np.zeros((U1+1,W),bool)
for u in range(U1+1):
    bad=np.zeros(W,bool)
    for s in S:
        if u-s<0: continue
        pr=X[u-s]; bad[:W-s]|=pr[s:]; bad[s:]|=pr[:W-s]; bad[:s]|=pr[s:0:-1][:s]
    X[u]=((dd-u)%2==0)&(dd%n!=0)&(dd<=u)&~bad
dw=np.arange(Wd); R=np.array([X[2*a+dw,dw] for a in range(a1)])
B=np.zeros((q,p),bool)
for r in range(q):
    a=1000+((r-1000)%q)
    for c in range(p):
        d=1200+((c-1200)%p); B[r,c]=X[2*a+d,d]
Y=int(np.lcm(p,n))
def cert(pi):
    e0=[]
    for a in range(a1):
        lo=max([M]+[e0[a-s]-s for s in S if a>=s]); r=R[a]
        eq=(r[lo:Wd-pi]==r[lo+pi:Wd]).astype(np.int32)
        if len(eq)<M: return None
        c=np.convolve(eq,np.ones(M,np.int32),"valid"); z=np.nonzero(c==M)[0]
        if not len(z): return None
        e0.append(lo+int(z[0]))
    return e0
for k in range(1,13):
    e0=cert(Y*k)
    if e0: break
if not e0: print("S",S,"n",n,"NO CERT"); sys.exit()
pi=Y*k; lam=0; ok=True
HS=HS or M
for a in range(a1-HS,a1):
    f=B[a%q,dw%p]&(dw%n!=0); top=e0[a]+pi; ok&=top<=Wd
    z=np.nonzero((R[a]!=f)[:top])[0]; lam=max(lam,int(z[-1])+1 if len(z) else 0)
    # tail equals F on one full period beyond e0  => for all d
    ok&=bool((R[a]==f)[e0[a]:top].all())
print("S",S,"n",n,"q",q,"p",p,"a1",a1,"| rows 0..%d certified pi-periodic, pi=%d, max preperiod %d | strip rows %d..%d = F for ALL d >= lam0 = %d : %s"%(a1-1,pi,max(e0),a1-HS,a1-1,lam,ok))
