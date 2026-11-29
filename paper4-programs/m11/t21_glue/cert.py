"""cert.py WALL [scan] : checks the repaired certificate (GLUE.md section R, conditions R1-R9) for a one-front
zigzag on the exact F-continuation Z (zgen.py). WALL = A ({1,2,5,6,12}5) or B ({1,2,7,9,10,12}7).
Every check is an exact cell-by-cell equality on a bounded window of Z, or integer arithmetic. Track 21 repair.
Track 34 (review d971b1a): held-column violations enter the verdict; R8 (non-degeneracy), R9 (rest periods of the
phases) and R5 (from strip_all.txt, when the game has a line there) are checked.
Run: nice .venv/bin/python -I m11/t21_glue/cert.py A"""
import sys, math, numpy as np
from fractions import Fraction as Fr
sys.path.insert(0,"m11/t21_glue"); from zgen import gen
WALLS={
 "A":dict(S=[1,2,5,6,12],n=5,q=7,p=10,a1=312,ustar=3300,W=1500,Uk=101300,Ue=108500,
          beta0=101936,T0=None,T0scan=(2380,2440),so=(7,5),si=(7,5),Ko=2,Ki=2,tauB=14,tauE=14,PA=14,PD=10,
          om=100,rb=160,re=160,hb=290,he=290,wb=310,we=310),
 "B":dict(S=[1,2,7,9,10,12],n=7,q=11,p=14,a1=312,ustar=3300,W=2000,Uk=None,Ue=None,
          beta0=None,T0=None,T0scan=None,so=(11,7),si=(11,7),Ko=2,Ki=2,tauB=22,tauE=22,PA=22,PD=14,
          om=120,rb=210,re=210,hb=380,he=380,wb=370,we=370),
}
import json,os
if os.path.exists("m11/t21_glue/cert_params.json"): 
    for k,v in json.load(open("m11/t21_glue/cert_params.json")).items(): WALLS[k].update(v)
C=WALLS[sys.argv[1]]; S=C["S"]; n=C["n"]; m=max(S); W=C["W"]; Uk=C["Uk"]; Ue=C["Ue"]
G=gen(S,n,C["q"],C["p"],C["a1"],C["ustar"],W,Uk,Ue); Z=G["Z"]; Ff=G["Ff"]
print("wall",sys.argv[1],"S",S,"n",n,"| Z window u in [%d,%d], d < %d | Lemma C check-strip violations: %d"%(Uk,Ue,W,G["viol"]))
UU=np.arange(Uk,Ue+1)[:,None]; DD=np.arange(W)[None,:]
def shift_eq(mask,tv):
    """count cells c in mask with c-tv in window where Z(c) != Z(c - tv); returns (bad, tested)"""
    tau,sig=tv; H=Z.shape[0]
    u0=max(0,tau); u1=min(H,H+tau); d0=max(0,sig); d1=min(W,W+sig)
    a=Z[u0:u1,d0:d1]; b=Z[u0-tau:u1-tau,d0-sig:d1-sig]; mk=mask[u0:u1,d0:d1]
    return int((mk&(a!=b)).sum()), int(mk.sum()), int(mask.sum())
if len(sys.argv)>2 and sys.argv[2]=="scan":
    b0=C["beta0"]; box=(abs(UU-b0)<=C["hb"])&(DD<=C["wb"])
    for T in range(C["T0scan"][0],C["T0scan"][1]+1,2):
        bad,t,_=shift_eq(np.roll(box,T,axis=0),(T,0))
        if bad<50: print("T0 candidate",T,"mismatches",bad,"of",t)
    sys.exit()
om,rb,re_,hb,he,wb,we=[C[k] for k in ("om","rb","re","hb","he","wb","we")]
(to,so_),(ti,si_)=C["so"],C["si"]; Ko,Ki=C["Ko"],C["Ki"]; vo=Fr(so_,to); vi=Fr(si_,ti)
T0=C["T0"]; b0=C["beta0"]; B=Ko*so_; Th=Ko*to+Ki*ti; ok=True
def rep(name,cond,extra=""):
    global ok; ok&=bool(cond); print(("PASS " if cond else "FAIL ")+name+(" | "+extra if extra else ""))
rep("R1 held-column check (Lemma C check strip): 0 violations, so the window is the exact F-continuation", G["viol"]==0, "%d violations"%G["viol"])
# ---- R5 anchoring: (G2) from strip_all.txt (strip.py output), a1 >= m, (G3) u* >= 2a1 + lam0 + 2m
_key="S %s n %d q %d p %d a1 %d |"%(S,n,C["q"],C["p"],C["a1"]); _sf="m11/t21_glue/strip_all.txt"
_ln=[l for l in open(_sf) if l.startswith(_key)] if os.path.exists(_sf) else []
if _ln:
    lam0=int(_ln[-1].split("lam0 =")[1].split(":")[0]); g2=_ln[-1].strip().endswith(": True")
    rep("R5 anchoring: strip (G2) certified with lam0 = %d; a1 = %d >= m = %d; u* = %d >= 2a1 + lam0 + 2m = %d"%(lam0,C["a1"],m,C["ustar"],2*C["a1"]+lam0+2*m),
        g2 and C["a1"]>=m and C["ustar"]>=2*C["a1"]+lam0+2*m)
else: print("NOTE R5 not checked here: no line for this game in strip_all.txt (run strip.py; R5 stays an external hypothesis)")
# ---- skeleton (exact rationals)
b1=b0+T0; b2=b1+T0+Th; e0=(vo*b0+vi*b1)/(vo+vi); E0=vo*(e0-b0); e1=e0+T0+Ko*to; E1=E0+B; e2=e1+T0+Th+Ko*to; E2=E1+B
tb=(T0,0); te=(T0+Ko*to,B)
print("skeleton: beta0 %d beta1 %d beta2 %d | eps0 %s eps1 %s | E0 %s E1 %s | t_b %s t_e %s | B %d Theta %d"%(b0,b1,b2,float(e0),float(e1),float(E0),float(E1),tb,te,B,Th))
# ---- R7 arithmetic
rep("R7a lattice: T0, Theta even; t_e, s_o, s_i in L; K_o,K_i >= 0; K_o*sig_o = K_i*sig_i",
    T0%2==0 and Th%2==0 and B%n==0 and (te[0]-B)%2==0 and so_%n==0 and (to-so_)%2==0 and si_%n==0 and (ti-si_)%2==0 and Ko>=0 and Ki>=0 and Ko*so_==Ki*si_)
rep("R7b tau_B | Theta and tau_E | Theta, both even", Th%C["tauB"]==0 and Th%C["tauE"]==0 and C["tauB"]%2==0 and C["tauE"]%2==0)
rep("R7e periods in L: PA, PD even, n | PD, n | p (glueR2 review issue 2)", C["PA"]%2==0 and C["PD"]%2==0 and C["PD"]%n==0 and C["p"]%n==0)
# ---- R6 geometry (finite inequalities)
vmin=min(vo,vi); vmax=max(vo,vi)
g=[om>=4*m+1, vmin*rb>=om+m, rb+m<=hb, re_+m<=he, vmin*re_>4*m, vmin*hb>=2*om, vmin*he>=2*om, wb>=vmax*hb+om, we>=vmax*he+om,
   e0-he+m>=b0+hb, b1-hb+m>=e0+he, E0>=wb+we+2*m,
   (e0-re_)-(b0+rb)>=to+m, (b1-rb)-(e0+re_)>=ti+m, (b1-rb)-(b0+rb)>=C["tauB"]+m, (e1-re_)-(e0+re_)>=C["tauE"]+m, vmax<1, T0>0, B<T0,
   (e0-he)-(b0+hb)>=to+m, (b1-hb)-(e0+he)>=ti+m,
   T0-2*hb>=C["tauB"], T0+Ko*to-2*he>=C["tauE"]]   # glueR2 review issue 1: base overlaps hold a rest period
rep("R6 geometry inequalities (23)",all(g),str([i for i,x in enumerate(g) if not x]))
# ---- piece masks (integer arithmetic: multiply by common denominator)
def ge(x,fr):  return x*fr.denominator>=fr.numerator          # x >= fr, x integer array
def le(x,fr):  return x*fr.denominator<=fr.numerator
def oline(bj): return lambda U: vo*1*(U-bj)          # symbolic helpers below use explicit integer forms
def strip_mask(kind,bj,ulo,uhi):   # |d - line(u)| <= om, ulo <= u <= uhi ; out: d = vo(u-bj); in: d = vi(bj-u)
    if kind=="o": num=so_*(UU-bj); den=to
    else: num=si_*(bj-UU); den=ti
    return (np.abs(DD*den-num)<=om*den)&ge(UU,Fr(ulo))&le(UU,Fr(uhi))
Bb=(np.abs(UU-b0)<=hb)&(DD<=wb)
def Etile(ej,Ej): return ge(UU,ej-he)&le(UU,ej+he)&ge(DD,Ej-we)
Be=Etile(e0,E0)
O0=strip_mask("o",b0,b0+rb,e0-re_); I0=strip_mask("i",b1,e0+re_,b1-rb); O1=strip_mask("o",b1,b1+rb,e1-re_)
SB0=ge(UU,Fr(b0+rb))&le(UU,Fr(b1-rb))&(DD<=om); SE0=ge(UU,e0+re_)&le(UU,e1-re_)&ge(DD,E1-om)
lo=om-4*m
# QL0: lo <= d <= min(o_0,i_0)(u) - lo ; QR0: max(i_0,o_1)(u) + lo <= d <= E1 - lo
QL0=(DD>=lo)&((DD+lo)*to<=so_*(UU-b0))&((DD+lo)*ti<=si_*(b1-UU))
QR0=((DD-lo)*ti>=si_*(b1-UU))&((DD-lo)*to>=so_*(UU-b1))&le(DD,E1-lo)&ge(UU,e0)&le(UU,e1)
for nm,mk in (("B_b",Bb),("B_e",Be),("O_0",O0),("I_0",I0),("O_1",O1),("SB_0",SB0),("SE_0",SE0),("QL_0",QL0),("QR_0",QR0)):
    us=np.nonzero(mk.any(axis=1))[0]; assert len(us) and us[0]>m+max(to,ti,C["tauB"],C["tauE"]) and us[-1]<Z.shape[0]-1, nm+" leaves window"
# ---- R1: F bulk solution on a full period block; t_e, (Theta,0), (tau_E,0) periods of F
def bulk_ok(P,A,D):
    u=np.arange(0,A)[:,None]+10*A+m; d=np.arange(0,D)[None,:]+10*D+m
    bad=np.zeros((A,D),bool)
    for s in S: bad|=P(u-s,d+s)|P(u-s,d-s)
    return bool((P(u,d)==(((d-u)%2==0)&(d%n!=0)&~bad)).all())
def per_ok(P,A,D,v):
    u=np.arange(0,A)[:,None]+10*A; d=np.arange(0,D)[None,:]+10*D
    return bool((P(u+v[0],d+v[1])==P(u,d)).all())
q,p=C["q"],C["p"]; AF=2*q; DF=p*2*q//math.gcd(p,2*q)
Fg=lambda u,d: Ff(u+0*d,d+0*u)
rep("R1 F bulk solution on a period block %dx%d; periods (2q,0),(p,p)"%(AF,DF), bulk_ok(Fg,AF,DF) and per_ok(Fg,AF,DF,(2*q,0)) and per_ok(Fg,AF,DF,(p,p)))
rep("R7c t_e, (Theta,0), (tau_E,0) in Per(F)", per_ok(Fg,AF,DF,te) and per_ok(Fg,AF,DF,(Th,0)) and per_ok(Fg,AF,DF,(C["tauE"],0)))
emax=int(G["edge"][Uk:Ue+1].max()); rep("Z = F for all d > %d on every window row (edge), so tiles/strips are F out to the held end"%emax, emax<W-6*m-B)
# ---- R8 non-degeneracy: the edge of generation 0 is carried by the edge tile / edge rest strip core
_ua=-((-(e0-he)).__floor__()); _ub=-((-(e1-he)).__floor__())          # ceil: integer u with eps0-h_e <= u < eps1-h_e
emax0=int(G["edge"][_ua:_ub].max()); thr=E1-om+m
rep("R8 non-degeneracy: max e(u) over eps0-h_e <= u < eps1-h_e is %d >= E1 - omega + m = %s"%(emax0,float(thr)), emax0>=thr)
# ---- R2 phases
PA,PD=C["PA"],C["PD"]
def fit(u0,d0):
    blk=Z[u0-Uk:u0-Uk+PA,d0:d0+PD].copy()
    return lambda u,d: blk[(u-u0)%PA,(d-d0)%PD]
uL=int(e0)-PA//2; dL=int(E0/2); uR=b1-PA//2; dR=int(E1/2)
assert QL0[uL-Uk:uL-Uk+PA,dL:dL+PD].all() and QR0[uR-Uk:uR-Uk+PA,dR:dR+PD].all(), "phase sample blocks not inside QL_0 / QR_0"
PL=fit(uL,dL); PR=fit(uR,dR)
for nm,P,mk in (("P_L",PL,QL0),("P_R",PR,QR0)):
    rep("R2 %s (periods (%d,0),(0,%d)) is a bulk solution on a period block"%(nm,PA,PD), bulk_ok(P,PA,PD))
    bad=int((mk&(Z!=P(UU,DD))).sum()); rep("R2 Z = %s on Q%s_0"%(nm,nm[-1]), bad==0, "%d of %d cells differ"%(bad,int(mk.sum())))
    rep("R7d s_o, s_i, (Theta,0) in Per(%s)"%nm, per_ok(P,PA,PD,(to,so_)) and per_ok(P,PA,PD,(ti,-si_)) and per_ok(P,PA,PD,(Th,0)))
rep("R9 rest periods of the phases: (tau_B,0) = (%d,0) in Per(P_L), (tau_E,0) = (%d,0) in Per(P_R)"%(C["tauB"],C["tauE"]),
    per_ok(PL,PA,PD,(C["tauB"],0)) and per_ok(PR,PA,PD,(C["tauE"],0)))
# ---- R3 flights and rest strips: invariance on the strip
for nm,mk,v in (("O_0 under s_o",O0,(to,so_)),("I_0 under s_i",I0,(ti,-si_)),("O_1 under s_o",O1,(to,so_)),
                ("SB_0 under (tau_B,0)",SB0,(C["tauB"],0)),("SE_0 under (tau_E,0)",SE0,(C["tauE"],0))):
    mk2=mk.copy(); tau,sig=v
    sh=np.zeros_like(mk); H=Z.shape[0]
    d0=max(0,sig); d1=min(W,W+sig); sh[tau:,d0:d1]=mk[:H-tau,d0-sig:d1-sig]      # sh = mask translated by v
    bad,t,_=shift_eq(mk&sh,v); rep("R3 Z invariant on "+nm, bad==0 and t>0, "%d of %d cell pairs differ"%(bad,t))
# ---- R4 alignment (the reviewer's C4b): generation-1 pieces are the translates of generation-0 pieces, in Z
def tr(mask,v):
    tau,sig=v; H=Z.shape[0]; sh=np.zeros_like(mask); d0=max(0,sig); d1=min(W,W+sig); sh[tau:,d0:d1]=mask[:H-tau,d0-sig:d1-sig]; return sh
for nm,mk,v in (("tile B_b + t_b",Bb,tb),("tile B_e + t_e",Be&(DD<W-B),te),("strip O_0 + t_b (inside O_1)",O0,tb)):
    t1=tr(mk,v); bad,t,_=shift_eq(t1,v); rep("R4 Z = translate of Z on "+nm, bad==0 and t==int(mk.sum()), "%d of %d cells differ"%(bad,t))
rep("R4 O_0 + t_b lies inside O_1", bool((~tr(O0,tb)|O1).all()))
print("RESULT wall %s: %s | B = %d, Theta = %d, 4B^2/Theta = %s (M(a)^2 ~ this times a), T0 = %d"%(sys.argv[1],"ALL CONDITIONS HOLD" if ok else "SOME CONDITION FAILS",B,Th,Fr(4*B*B,Th),T0))
# ---- prediction test (not part of the certificate): generation-2 tiles, where the window reaches them
for nm,mk,v in (("B_b + t_b + (t_b+(Theta,0))",Bb,(2*T0+Th,0)),("B_e + t_e + (t_e+(Theta,0))",Be&(DD<W-2*B),(2*te[0]+Th,2*B))):
    if v[0]+np.nonzero(mk.any(axis=1))[0][-1]<Z.shape[0]:
        t2=tr(mk,v); bad,t,_=shift_eq(t2,v); print("prediction (Theorem G-R part 1, generation 2): Z = translate on",nm,":",bad,"of",t,"cells differ")
    else: print("prediction: window too short for",nm)
