"""probe5.py : adversarial certificate with B > 0 on the BOUNDED game F1 n=24 = ({1,2,24,25}, 24), whose stationary
band reaches d = 623 >= 23m+5+n = 604, so R8 can be met together with R6 (unlike ({1,2},3) of probe3).
Unmodified cert.py logic, one extra WALLS entry (exec trick of review_probe/probe3.py). Expect FAIL somewhere else
(R2 / R3 / R4): if it printed ALL CONDITIONS HOLD a hypothesis would still be missing."""
import sys
n=24; S=[1,2,n,n+1]; m=n+1; q=(n+2)//2; p=n*(n+2)//2
om=4*m+1; so=(52,24); T0=2860; h=438; w=304; r=273
us=2*(1000+q)+1200+p+2+50; us+=us%2; b0=us+1+h+2*52+m+60; b0+=b0%2
D=dict(S=S,n=n,q=q,p=p,a1=400,ustar=us,W=n*(n+2)+6*m+200,Uk=us+1,Ue=b0+T0+T0//2+so[0]+h+40,beta0=b0,T0=T0,T0scan=None,
       so=so,si=so,Ko=1,Ki=1,tauB=52,tauE=52,PA=52,PD=p,om=om,rb=r,re=r,hb=h,he=h,wb=w,we=w)
if len(sys.argv)>1: D.update(eval(sys.argv[1]))
print("adversarial certificate:",D)
src=open("m11/t21_glue/cert.py").read(); assert src.count("C=WALLS[sys.argv[1]]")==1
src=src.replace("C=WALLS[sys.argv[1]]",'WALLS["D"]=DEGEN; C=WALLS[sys.argv[1]]')
sys.argv=["cert.py","D"]; exec(compile(src,"cert.py(+wall D)","exec"),{"DEGEN":D,"__name__":"__main__"})
