"""probe4.py : bounded games with a TALL stationary band (candidates for defeating R8).
R6 forces the R8 threshold E_1 - om + m >= 5*om + 3m + B >= 23m + 5 + n, so a bounded game can only pass R8 if its
stationary band reaches d >= 23m + 5 + n. F1 = ({1,2,n,n+1}, n), n = 0 mod 6 has a band to d = n(n+2)-1; n = 24, 30
are the first with band >= 23m+5+n. This probe builds Z (zgen.gen) and reports: edge profile, u-period of the band,
and whether the band interior is doubly periodic (needed for R2: Z = P_L on a region of height >= 4*om)."""
import sys, numpy as np
sys.path.insert(0,"m11/t21_glue"); from zgen import gen
n=int(sys.argv[1]); S=[1,2,n,n+1]; m=n+1; q=(n+2)//2; p=n*(n+2)//2
H=n*(n+2); W=H+6*m+200; us=2*(1000+q)+1200+p+2+50; us+=us%2; Uk=us+1; Ue=Uk+2600
G=gen(S,n,q,p,400,us,W,Uk,Ue); Z=G["Z"]; e=G["edge"][Uk:Ue+1]
print("game",S,n,"m",m,"q",q,"p",p,"| viol",G["viol"],"| edge over window: min",e.min(),"max",e.max(),"| 23m+5+n =",23*m+5+n)
U=np.arange(Uk,Ue+1)[:,None]; D=np.arange(W)[None,:]; F=G["Ff"](U,D)
pu=next((k for k in range(2,1300,2) if (Z[k:]==Z[:-k]).all()),None); print("least u-period of Z on the window:",pu)
pe=next((k for k in range(1,1300) if (e[k:]==e[:-k]).all()),None); print("least u-period of e:",pe,"| distinct e values",sorted(set(e.tolist()))[-6:])
om=4*m+1; lo=om-4*m
# is the band interior doubly periodic? look for (0,k) or (t,k) periods on d in [om, H-om)
blk=Z[:1200,om:H-om]
best=[]
for k in range(n,4*n*(n+2)//8+1,n):
    for t in range(0,(pu or 60)+1,1):
        if (t-k)%2: continue
        a=blk[t:,k:]; b=blk[:blk.shape[0]-t,:blk.shape[1]-k]
        if a.size and (a==b).all(): best.append((t,k))
print("exact periods (t,k), k>0, of Z on rows d in [%d,%d):"%(om,H-om), best[:10] if best else "NONE (band interior is not doubly periodic: R2 cannot hold for any phase region of height >= 4*omega)")
print("fraction of band cells d<H with Z != F:", float((Z[:, :H]!=F[:, :H]).mean()))
