"""probe2.py WALL : (i) the phase of generation j is the TRANSLATE T_{V^b_j}P_L / T_{V^e_j}P_R, not P_L / P_R themselves.
(ii) scan for a small bounded game (u-periodic table) to use as a degenerate instance."""
import sys, numpy as np
from fractions import Fraction as Fr
sys.path.insert(0,"m11/t21_glue")
if sys.argv[1]=="scan":
    import itertools
    def table(S,n,U1):
        M=max(S);W=U1+2*M+2;dd=np.arange(W);X=np.zeros((U1+1,W),bool)
        for u in range(U1+1):
            bad=np.zeros(W,bool)
            for s in S:
                if u-s<0: continue
                pr=X[u-s]; bad[:W-s]|=pr[s:]; bad[s:]|=pr[:W-s]; bad[:s]|=pr[s:0:-1][:s]
            X[u]=((dd-u)%2==0)&(dd%n!=0)&(dd<=u)&~bad
        return X
    for S,n in (([1,2],3),([1,2],4),([1,3],4),([1,2,3],4),([1,2],5),([1,4],5),([2,3],5),([1,2,4],5),([1,3,4],7),([1,2,5,6,12],5)):
        U1=1600; X=table(S,n,U1); out=[]
        for rho in range(2,121,2):
            # cells with a >= 100 on rows 1000..U1-rho : d <= u-200
            ok=True
            for u in range(1000,U1-rho+1,7):
                if not (X[u,:u-200]==X[u+rho,:u-200]).all(): ok=False;break
            if ok: out.append(rho); break
        print(S,n,"least u-period on a>=100, u in [1000,1600]:",out)
    sys.exit()
from zgen import gen
P={"A":dict(S=[1,2,5,6,12],n=5,q=7,p=10,W=1500,Uk=101300,Ue=108500,b0=101936,T0=2404,to=7,so=5,K=2,PA=14,PD=10,om=100),
   "B":dict(S=[1,2,7,9,10,12],n=7,q=11,p=14,W=2000,Uk=112300,Ue=121300,b0=112764,T0=3182,to=11,so=7,K=2,PA=22,PD=14,om=120)}[sys.argv[1]]
S=P["S"];n=P["n"];m=max(S);W=P["W"];Uk=P["Uk"];Ue=P["Ue"]
G=gen(S,n,P["q"],P["p"],312,3300,W,Uk,Ue);Z=G["Z"];H=Z.shape[0]
U=np.arange(Uk,Ue+1)[:,None];D=np.arange(W)[None,:]
b0=P["b0"];T0=P["T0"];to=P["to"];so=P["so"];K=P["K"];om=P["om"];v=Fr(so,to)
B=K*so;Th=2*K*to;lo=om-4*m;PA,PD=P["PA"],P["PD"]
bet=[b0,b0+T0,b0+2*T0+Th,b0+3*T0+3*Th]; e0=Fr(bet[0]+bet[1],2);E0=v*(e0-b0)
eps=[e0+j*(T0+K*to)+(j*(j-1)//2)*Th for j in range(4)]; E=[E0+j*B for j in range(4)]
def fit(u0,d0):
    blk=Z[u0-Uk:u0-Uk+PA,d0:d0+PD].copy(); return lambda u,d: blk[(u-u0)%PA,(d-d0)%PD]
PL=fit(int(e0)-PA//2,int(E0/2)); PR=fit(bet[1]-PA//2,int(E[1]/2))
for j in (0,1,2):
    Vb=(j*T0+(j*(j-1)//2)*Th,0); Ve=(Vb[0]+j*K*to,j*B)
    QL=(D>=lo)&((D+lo)*to<=so*(U-bet[j]))&((D+lo)*to<=so*(bet[j+1]-U))
    QR=((D-lo)*to>=so*(bet[j+1]-U))&((D-lo)*to>=so*(U-bet[j+1]))&(D<=float(E[j+1]-lo))&(U>=float(eps[j]))&(U<=float(eps[j+1]))
    for nm,Q,Pf,V in (("QL",QL,PL,Vb),("QR",QR,PR,Ve)):
        k=int(Q.sum())
        if k==0: print("gen",j,nm,"outside window"); continue
        print("gen %d %s (%d cells in window): Z != P : %d ; Z != T_V P (V=%s): %d"%(j,nm,k,int((Q&(Z!=Pf(U,D))).sum()),V,int((Q&(Z!=Pf(U-V[0],D-V[1]))).sum())))
