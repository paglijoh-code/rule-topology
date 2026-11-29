"""probe1.py WALL : referee probes for Theorem G-R (independent masks, same zgen).
(a) periods the proof of R.4(c) uses but R7/cert.py do not list: t_b, t_e, (tau_B,0), (tau_E,0) in Per(P_L), Per(P_R)
(b) non-degeneracy: a cell of the edge tile E_0 with Z != F
(c) conclusion on cells outside the certificate: Z on generation-1 pieces I_1, SB_1, QL_1, QR_1 (as far as the window reaches)
(d) T0 pinning: mismatches of the boundary-tile equality for T0 +- 2..+-Theta"""
import sys, json, numpy as np
from fractions import Fraction as Fr
sys.path.insert(0,"m11/t21_glue"); from zgen import gen
P={"A":dict(S=[1,2,5,6,12],n=5,q=7,p=10,W=1500,Uk=101300,Ue=108500,b0=101936,T0=2404,to=7,so=5,K=2,tB=14,PA=14,PD=10,om=100,r=160,h=290,w=310),
   "B":dict(S=[1,2,7,9,10,12],n=7,q=11,p=14,W=2000,Uk=112300,Ue=121300,b0=112764,T0=3182,to=11,so=7,K=2,tB=22,PA=22,PD=14,om=120,r=260,h=400,w=380)}[sys.argv[1]]
S=P["S"];n=P["n"];m=max(S);W=P["W"];Uk=P["Uk"];Ue=P["Ue"]
G=gen(S,n,P["q"],P["p"],312,3300,W,Uk,Ue);Z=G["Z"];Ff=G["Ff"];H=Z.shape[0]
assert G["viol"]==0
U=np.arange(Uk,Ue+1)[:,None];D=np.arange(W)[None,:]
F=np.array([Ff(u,np.arange(W)) for u in range(Uk,Ue+1)])
b0=P["b0"];T0=P["T0"];to=P["to"];so=P["so"];K=P["K"];om=P["om"];r=P["r"];h=P["h"];w=P["w"];v=Fr(so,to)
B=K*so;Th=2*K*to;b1=b0+T0;b2=b1+T0+Th;e0=Fr(b0+b1,2);E0=v*(e0-b0);e1=e0+T0+K*to;E1=E0+B;e2=e1+T0+Th+K*to;E2=E1+B;lo=om-4*m
print("skeleton",b0,b1,b2,float(e0),float(e1),float(e2),float(E0),float(E1),"window",Uk,Ue)
def Zat(uu,dd): return Z[uu-Uk,dd]
# phases fitted as cert.py does
PA,PD=P["PA"],P["PD"]
def fit(u0,d0):
    blk=Z[u0-Uk:u0-Uk+PA,d0:d0+PD].copy(); return lambda u,d: blk[(u-u0)%PA,(d-d0)%PD]
PL=fit(int(e0)-PA//2,int(E0/2)); PR=fit(b1-PA//2,int(E1/2))
def per(Pf,vv):
    u=np.arange(PA)[:,None]+10*PA; d=np.arange(PD)[None,:]+10*PD
    return bool((Pf(u+vv[0],d+vv[1])==Pf(u,d)).all())
tb=(T0,0); te=(T0+K*to,B)
for nm,Pf in (("P_L",PL),("P_R",PR)):
    print("(a)",nm,"periods: t_b",per(Pf,tb),"t_e",per(Pf,te),"(tau_B,0)",per(Pf,(P["tB"],0)),"(2,0)",per(Pf,(2,0)),"(1,%d)"%(n),per(Pf,(1,n)),"| equals F on block:",bool((Pf(U[:50],D[:, :200])==F[:50,:200]).all()))
# (b)
Et=(U>=e0-h)&(U<=e0+h)&(D>=E0-w)
print("(b) cells of E_0 with Z != F:",int((Et&(Z!=F)).sum()),"| max d of such:",int(np.nonzero((Et&(Z!=F)).any(axis=0))[0].max()),"| E0-w_e =",float(E0-w))
edge=np.array([ (np.nonzero(Z[i]!=F[i])[0].max() if (Z[i]!=F[i]).any() else -1) for i in range(H)])
def wmax(a,b): return int(edge[int(np.ceil(a))-Uk:int(np.ceil(b))-Uk].max())
print("    window max of e: gen0 [eps0-h,eps1-h) =",wmax(e0-h,e1-h),"; gen1 [eps1-h, min(eps2-h,Ue)) =",wmax(e1-h,min(e2-h,Ue)),"; B =",B,"(gen1 window complete:",bool(e2-h<=Ue),")")
# (c) generation-1 pieces, predicted by the theorem, not in the certificate
def cmp(mask,field,name):
    k=int(mask.sum()); bad=int((mask&(Z!=field)).sum()); print("(c)",name,":",bad,"of",k,"cells differ")
def shifted(tau,sig):
    out=np.zeros_like(Z); ok=np.zeros_like(Z)
    d0=max(0,sig); d1=min(W,W+sig)
    out[tau:,d0:d1]=Z[:H-tau,d0-sig:d1-sig]; ok[tau:,d0:d1]=True; return out,ok
inW=(U<=Ue)
QL1=(D>=lo)&((D+lo)*to<=so*(U-b1))&((D+lo)*to<=so*(b2-U)); cmp(QL1,PL(U,D),"Z = P_L on QL_1 (part in window: u<=%d, beta2=%d)"%(Ue,b2))
QR1=((D-lo)*to>=so*(b2-U))&((D-lo)*to>=so*(U-b2))&(D*E2.denominator<=(E2-lo).numerator*1) if False else ((D-lo)*to>=so*(b2-U))&((D-lo)*to>=so*(U-b2))&(D<=float(E2-lo))&(U>=float(e1))&(U<=float(e2))
cmp(QR1,PR(U,D),"Z = P_R on QR_1 (part in window)")
# I_1 = (I_0 prolonged) + t_e : check Z(c)=Z(c-t_e) on I_0+t_e, and s_i-invariance of Z on I_1
I0=(np.abs(D*to-so*(b1-U))<=om*to)&(U>=float(e0+r))&(U<=b1-r)
I1=(np.abs(D*to-so*(b2-U))<=om*to)&(U>=float(e1+r))&(U<=b2-r)
sh,ok=shifted(*te); I0t=np.zeros_like(I0); I0t[te[0]:,B:]=I0[:H-te[0],:W-B]
cmp(I0t,sh,"Z = T_{t_e}Z on I_0 + t_e (%s inside I_1)"%bool((~I0t|I1).all()))
sh,ok=shifted(to,-so); I1s=np.zeros_like(I1); I1s[to:,:W-so]=I1[:H-to,so:]
cmp(I1&I1s,sh,"Z s_i-invariant on I_1")
SB1=(U>=b1+r)&(U<=b2-r)&(D<=om); sh,ok=shifted(P["tB"],0); SB1s=np.zeros_like(SB1); SB1s[P["tB"]:]=SB1[:H-P["tB"]]
cmp(SB1&SB1s,sh,"Z (tau_B,0)-invariant on SB_1")
SB0=(U>=b0+r)&(U<=b1-r)&(D<=om); sh,ok=shifted(T0+Th,0)   # SB_1 field = T_{t_b} prolongation; residual Theta at the right end
m2=np.zeros_like(SB0); m2[T0:]=SB0[:H-T0]; sh,ok=shifted(T0,0); cmp(m2,sh,"Z = T_{t_b}Z on SB_0 + t_b")
# (d)
Bb=(np.abs(U-b0)<=h)&(D<=w)
res=[]
for dT in range(-Th,Th+1,2):
    T=T0+dT; mk=np.zeros_like(Bb); mk[T:]=Bb[:H-T]; sh,ok=shifted(T,0); res.append((dT,int((mk&(Z!=sh)).sum())))
print("(d) boundary tile mismatches by T0+dT:",[x for x in res if x[1]<2000],"| min over dT!=0:",min(x[1] for x in res if x[0]!=0))
