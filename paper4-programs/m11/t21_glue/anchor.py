"""anchor.py S n q p [a1 ustar U1] : numerical test of GLUE Lemma G (strip anchoring), track 21.
X = true table in (u,d), u=a+b, d=b-a>=0 (cells d>u do not exist).
F(a,d) = B[a mod q, d mod p]*[n !| d], B read from X on rows a in [1000,1000+q), d in [1200,1200+p).
Z = model: slab of X at rows ustar-M+1..ustar with every cell a < a1-M replaced by F, extended by F to the
right, then evolved by the half-line rule (reflection at d=0) on d < W, outer M columns held at F.
Checks: (S) X = F on the strip a1-M <= a < a1 for lam0 <= d (whole window); (Z) Z = F on the strip, u > ustar;
(G) Z = X on every cell with a >= a1-M, ustar < u <= U1; (N) control: how many cells with a < a1-M differ (the band).
Run: nice .venv/bin/python -I m11/t21_glue/anchor.py 1,2,5,6,12 5 7 10"""
import sys, numpy as np
S=[int(x) for x in sys.argv[1].split(",")]; n=int(sys.argv[2]); q=int(sys.argv[3]); p=int(sys.argv[4])
a1=int(sys.argv[5]) if len(sys.argv)>5 else 312; us=int(sys.argv[6]) if len(sys.argv)>6 else 2600; U1=int(sys.argv[7]) if len(sys.argv)>7 else 6000
M=max(S); W=U1+2*M+2; dd=np.arange(W)
def step(X,u,exist):
    bad=np.zeros(W,bool)
    for s in S:
        if u-s<0: continue
        pr=X[u-s]
        bad[:W-s]|=pr[s:]
        bad[s:]|=pr[:W-s]
        bad[:s]|=pr[s:0:-1][:s] if s>0 else False
    legal=((dd-u)%2==0)&(dd%n!=0)
    if exist: legal&=dd<=u
    return legal&~bad
X=np.zeros((U1+1,W),bool)
for u in range(U1+1): X[u]=step(X,u,True)
B=np.zeros((q,p),bool)
for r in range(q):
    a=1000+((r-1000)%q)
    for c in range(p):
        d=1200+((c-1200)%p); B[r,c]=X[2*a+d,d]
def F(u):
    a=(u-dd)//2; return B[a%q,dd%p]&(dd%n!=0)&((dd-u)%2==0)
# F is a bulk solution? (one period block, no reflection)
def Fa(a,d): return bool(B[a%q,d%p]) and d%n!=0
L=int(np.lcm(p,n)); f1=all(Fa(a,d)==(d%n!=0 and not any(Fa(a-s,d+s) or Fa(a,d-s) for s in S)) for a in range(q) for d in range(L))
print("S",S,"n",n,"q",q,"p",p,"M",M,"a1",a1,"ustar",us,"U1",U1,"| F bulk solution:",f1)
# (S) strip
lam0=None; bad=0; tot=0
worst=0
for a in range(a1-M,a1):
    last=-1
    for u in range(2*a,U1+1):
        d=u-2*a
        if X[u,d]!=Fa(a,d): last=d
    worst=max(worst,last)
print("(S) strip rows %d..%d: last d with X != F is %d (window d <= %d)"%(a1-M,a1-1,worst,U1-2*a1))
# edge of the slab
def edge(row,u,amin):
    lim=u-2*amin; z=np.nonzero((row!=F(u))[:max(lim+1,0)])[0]; return int(z[-1]) if len(z) else -1
E0=max(edge(X[u],u,a1-M) for u in range(us-M+1,us+1))
print("slab edge (a >= a1-M) E0 =",E0,"; ustar-2a1 =",us-2*a1,"needs >",max(E0,worst)+2*M)
Z=np.zeros((U1+1,W),bool)
for u in range(us-M+1,us+1):
    f=F(u); keep=dd<=u-2*(a1-M); Z[u]=np.where(keep,X[u],f)
viol=0
for u in range(us+1,U1+1):
    r=step(Z,u,False); f=F(u); r[W-M:]=f[W-M:]; Z[u]=r
    viol+=int((r[W-2*M:W-M]!=f[W-2*M:W-M]).sum())
print("Lemma C check strip violations:",viol)
g=0;gt=0;zs=0;zst=0;band=0;bandt=0;emax=0
for u in range(us+1,U1+1):
    lim=u-2*(a1-M); par=(dd-u)%2==0
    reg=(dd<=lim)&par; g+=int((Z[u]!=X[u])[reg].sum()); gt+=int(reg.sum())
    st=(dd<=lim)&(dd>u-2*a1)&par; zs+=int((Z[u]!=F(u))[st].sum()); zst+=int(st.sum())
    bd=(dd>lim)&(dd<=u)&par; band+=int((Z[u]!=X[u])[bd].sum()); bandt+=int(bd.sum())
    emax=max(emax,edge(X[u],u,a1))
print("(Z) Z != F on the strip: %d of %d cells"%(zs,zst))
print("(G) Z != X on a >= a1-M, u in (%d,%d]: %d of %d cells"%(us,U1,g,gt))
print("(N) control, band a < a1-M: Z != X on %d of %d cells"%(band,bandt))
print("max edge e(u) (a >= a1) over the run:",emax)
