"""probe6.py : arithmetic only. For walls A and B (cert.py WALLS + cert_params.json) evaluate the items the second
review asks to add: (i) rest stretches between tiles >= rest period (beta1-beta0-2h_b >= tau_B, eps1-eps0-2h_e >= tau_E);
(ii) no d-bounded mask reaches the window top W (strip tops E - v*r_e + om < W); (iii) phase/far periods lie in L."""
import json,re
from fractions import Fraction as Fr
src=open("m11/t21_glue/cert.py").read(); ns={}
exec(src[src.index("WALLS={"):src.index("import json,os")],ns); WALLS=ns["WALLS"]
for k,v in json.load(open("m11/t21_glue/cert_params.json")).items(): WALLS[k].update(v)
for k,C in WALLS.items():
    (to,so),(ti,si)=C["so"],C["si"]; vo,vi=Fr(so,to),Fr(si,ti); T0=C["T0"]; b0=C["beta0"]; b1=b0+T0; n=C["n"]; m=max(C["S"])
    e0=(vo*b0+vi*b1)/(vo+vi); E0=vo*(e0-b0); B=C["Ko"]*so; e1=e0+T0+C["Ko"]*to; E1=E0+B
    print("wall",k,"| (i) T0-2h_b = %d >= tau_B = %d : %s ; eps1-eps0-2h_e = %s >= tau_E = %d : %s"%(T0-2*C["hb"],C["tauB"],T0-2*C["hb"]>=C["tauB"],e1-e0-2*C["he"],C["tauE"],e1-e0-2*C["he"]>=C["tauE"]),
          "| (ii) tops: O_0,I_0 %.1f, O_1 %.1f, QR_0 %.1f < W = %d : %s"%(E0-min(vo,vi)*C["re"]+C["om"],E1-vo*C["re"]+C["om"],E1-C["om"]+4*m,C["W"],E1-min(vo,vi)*C["re"]+C["om"]<C["W"]-1),
          "| (iii) PA even %s, PD even %s, n|PD %s, n|p %s"%(C["PA"]%2==0,C["PD"]%2==0,C["PD"]%n==0,C["p"]%n==0))
