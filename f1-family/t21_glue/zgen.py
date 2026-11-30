"""zgen.py : the F-continuation Z of GLUE Lemma G on a window d < W, exact (track 21, repair).
gen(S,n,q,p,a1,ustar,W,Ukeep,Uend) builds the true table X up to ustar (full width), fits F at a~1000,d~1200,
takes the slab at ustar (X on a >= a1-m, F elsewhere), asserts slab = F for d >= W-2m, then evolves on d < W with the
outer m columns held at F and the next m columns (check strip, T9 Lemma C) compared with F on every row.
Returns dict: Z rows Ukeep..Uend (Z[u-Ukeep]), Ff(u, dd) -> F row, viol (check-strip violations, must be 0), Bq."""
import numpy as np
def gen(S,n,q,p,a1,ustar,W,Ukeep,Uend):
    M=max(S); need=2*(1000+q)+1200+p+2; assert ustar>=need and Ukeep>ustar
    Wx=ustar+2*M+2; dd=np.arange(Wx); X=np.zeros((ustar+1,Wx),bool)
    for u in range(ustar+1):
        bad=np.zeros(Wx,bool)
        for s in S:
            if u-s<0: continue
            pr=X[u-s]; bad[:Wx-s]|=pr[s:]; bad[s:]|=pr[:Wx-s]; bad[:s]|=pr[s:0:-1][:s]
        X[u]=((dd-u)%2==0)&(dd%n!=0)&(dd<=u)&~bad
    Bq=np.zeros((q,p),bool)
    for r in range(q):
        a=1000+((r-1000)%q)
        for c in range(p):
            d=1200+((c-1200)%p); Bq[r,c]=X[2*a+d,d]
    def Ff(u,d):
        d=np.asarray(d); ok=((d-u)%2==0)&(d%n!=0)
        return Bq[((u-d)//2)%q,d%p]&ok
    dw=np.arange(W); buf={}
    for u in range(ustar-M+1,ustar+1):
        full=np.where((u-dd)//2>=a1-M, X[u], Ff(u,dd))     # Lemma G slab
        assert (full[W-2*M:u+1]==Ff(u,dd)[W-2*M:u+1]).all(), "slab not F beyond W-2m"
        buf[u]=full[:W].copy()
    del X
    Z=np.zeros((Uend-Ukeep+1,W),bool); viol=0; edge=np.zeros(Uend+1,np.int32)
    for u in range(ustar+1,Uend+1):
        bad=np.zeros(W,bool)
        for s in S:
            pr=buf[u-s]; bad[:W-s]|=pr[s:]; bad[s:]|=pr[:W-s]; bad[:s]|=pr[s:0:-1][:s]
        row=((dw-u)%2==0)&(dw%n!=0)&~bad; f=Ff(u,dw)
        viol+=int((row[W-2*M:W-M]!=f[W-2*M:W-M]).sum()); row[W-M:]=f[W-M:]
        nz=np.nonzero(row!=f)[0]; edge[u]=nz[-1] if len(nz) else -1
        buf[u]=row; del buf[u-M]
        if u>=Ukeep: Z[u-Ukeep]=row
    return dict(Z=Z,Ff=Ff,viol=viol,Bq=Bq,edge=edge,M=M,W=W,Ukeep=Ukeep,Uend=Uend)
