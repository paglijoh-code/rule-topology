"""probe3.py : a DEGENERATE instance. Game S1={1,2}, n=3 is bounded (table u-periodic away from a start-up band).
Runs the UNMODIFIED logic of cert.py (source exec'd with one extra WALLS entry "D") on a certificate with B > 0.
If cert.py prints ALL CONDITIONS HOLD, R1-R4, R6, R7 as checked do not imply growth: a non-degeneracy hypothesis is missing."""
import sys, math, numpy as np
S=[1,2]; n=3; M=max(S); U1=3400; W=U1+2*M+2; dd=np.arange(W); X=np.zeros((U1+1,W),bool)
for u in range(U1+1):
    bad=np.zeros(W,bool)
    for s in S:
        if u-s<0: continue
        pr=X[u-s]; bad[:W-s]|=pr[s:]; bad[s:]|=pr[:W-s]; bad[:s]|=pr[s:0:-1][:s]
    X[u]=((dd-u)%2==0)&(dd%n!=0)&(dd<=u)&~bad
R=lambda a,d: X[2*a+d,d]
d=np.arange(1200,1260); a=np.arange(1000,1010)
p=next(k for k in range(1,40) if all((R(aa,d)==R(aa,d+k)).all() for aa in a))
q=next(k for k in range(1,40) if all((R(aa,d)==R(aa+k,d)).all() for aa in a))
# row preperiods (last d where row a differs from its tail), a = 312..1300
pre=[]
for aa in range(312,1000):
    row=R(aa,np.arange(0,700)); tail=R(aa,1200+((np.arange(0,700)-1200)%p)); nz=np.nonzero(row!=tail)[0]; pre.append(int(nz[-1])+1 if len(nz) else 0)
print("game",S,n,"| fitted q",q,"p",p,"| max row preperiod over a in [312,1000):",max(pre),"(bounded: first 300 rows max %d, last 300 rows max %d)"%(max(pre[:300]),max(pre[-300:])))
Hh=max(pre); PA=2*q; PD=p*PA//math.gcd(p,PA); L=PA*PD//math.gcd(PA,PD); L=L if L%2==0 else 2*L; L=L*n//math.gcd(L,n)
om=Hh+4*M+2; r=2*(om+M)+2; h=max(r+M,4*om); w=h//2+om+1
T0=4*(2*w+2*M)+4*L+2*h; T0+=(-T0)%(2*L)
b0=3300+h+2*L+M+50; b0+=(-b0)%2; e1=b0+T0//2+T0+2*L
DEGEN=dict(S=S,n=n,q=q,p=p,a1=312,ustar=3300,W=T0//4+L+om+8*M+60,Uk=3301,Ue=e1+h+20,beta0=b0,T0=T0,T0scan=None,
           so=(2*L,L),si=(2*L,L),Ko=1,Ki=1,tauB=PA,tauE=PA,PA=PA,PD=PD,om=om,rb=r,re=r,hb=h,he=h,wb=w,we=w)
print("degenerate certificate:",DEGEN)
src=open("m11/t21_glue/cert.py").read()
assert src.count("C=WALLS[sys.argv[1]]")==1
src=src.replace("C=WALLS[sys.argv[1]]",'WALLS["D"]=DEGEN; C=WALLS[sys.argv[1]]')
sys.argv=["cert.py","D"]; exec(compile(src,"cert.py(+wall D)","exec"),{"DEGEN":DEGEN,"__name__":"__main__"})
