"""cert39.py n k0 [json overrides] : G-R certificate for F1 = ({1,2,n,n+1}, n), n = 5 (mod 6), with every parameter
a closed form in (n, k0) (F1UNIFORM.md section 2). Runs m11/t21_glue/cert.py UNCHANGED in its checks: the source is
read, one WALLS entry is added at the line `C=WALLS[sys.argv[1]]` (the exec trick of t21_glue/review_probe2/probe5.py),
and the R5 strip file path is pointed at this folder's strip_F1.txt (strip.py output for n = 11, 17, 23; the n = 11
line is copied from t21_glue/strip_all.txt). Nothing else in cert.py is changed.
After cert.py's checks, an extra [computed] block (not part of the certificate) compares the fields cert.py fitted from Z
(F from zgen, P_L and P_R from Z) with T32's closed forms (m11/t32_F1wall/Fform.py) and prints the offsets kappa.
For n >= 29, zgen's F reference point d ~ 1200 lies in the transient; it is moved to d ~ dref = 3000 by exec'ing zgen.py's
source with that one constant changed (file on disk unchanged), and the strip lines come from strip39.py with the same dref.
Run: nice .venv/bin/python -I m11/t39_F1uniform/cert39.py 11      (k0 defaults to k0(n): 8 for n = 11, 6 for n >= 17)"""
import sys, json
def params(n, k0, **ov):
    assert n % 6 == 5 and n >= 11
    N = (n-1)//2; h = n+2; p = n*N; c = N*h; m = n+1
    rk = lambda k: (7*n*n+8*n-13)//2 + c*(k-2)*(k+7)//2         # T32 record rows (row a); u = 2a on the boundary
    lo = ov.get("lo", p - n + ov.get("dlo", 0))                    # phase margin lo = omega - 4m (front/edge layers are ~p wide)
    om = lo + 4*m
    r = ov.get("r", h*h + ov.get("dr", 0))                       # strips start h^2 after a tile centre (events are ~h^2 long); v r >= om + m
    ht = max(r+m, -(-(2*h*om)//n)) + ov.get("dht", 0)            # r + m <= h_t, v h_t >= 2 om
    wt = -(-(n*ht)//h) + om                                      # w_t >= v h_t + om
    T0 = 2*(c*(k0+3) - N)                                        # T32 boundary shift, u = 2a
    beta0 = 2*rk(k0) - 2*N*k0 + (n*n-4*n-9)//2 - h + ov.get("delta", 0)
    Th = 2*c; marg = 4*h + 2*m
    vo = n/h; b1 = beta0 + T0; e0 = (beta0 + b1)/2; E0 = vo*(e0 - beta0); E1 = E0 + p; e1 = e0 + T0 + N*h
    D = dict(S=[1,2,n,n+1], n=n, q=h, p=p, a1=312, so=(h,n), si=(h,n), Ko=N, Ki=N, tauB=2*h, tauE=2*h, PA=2*h, PD=2*n,
             om=om, rb=r, re=r, hb=ht, he=ht, wb=wt, we=wt, beta0=beta0, T0=T0, T0scan=None)
    Uk = beta0 - ht - (2*h + m + 4)
    Ue = int(e1 + ht) + 4 + (T0 + Th + 2*ht if ov.get("gen2") else 0)
    W = int(E1) + (3*p)//2 + 6*m + ov.get("dW", 0) + (2*p if ov.get("gen2") else 0)
    dref = ov.get("dref", 1200 if n <= 23 else 3000)   # zgen's F reference row d ~ dref (1200 is in the transient for n >= 29)
    ustar = max(3300, 2*(1000+h)+dref+p+2, W+2); ustar += ustar % 2
    assert Uk > ustar, ("window starts before u*", Uk, ustar)
    D.update(W=W, Uk=Uk, Ue=Ue, ustar=ustar, dref=dref)
    return D
if __name__ == "__main__":
    n = int(sys.argv[1]); k0 = int(sys.argv[2]) if len(sys.argv) > 2 and sys.argv[2] != "-" else (8 if n == 11 else 6)
    ov = json.loads(sys.argv[3]) if len(sys.argv) > 3 else {}
    D = params(n, k0, **ov); print("certificate:", json.dumps(D))
    src = open("m11/t21_glue/cert.py").read(); assert src.count("C=WALLS[sys.argv[1]]") == 1
    src = src.replace("C=WALLS[sys.argv[1]]", 'WALLS["F1"]=F1CERT; C=WALLS[sys.argv[1]]')
    assert src.count('_sf="m11/t21_glue/strip_all.txt"') == 1
    src = src.replace('_sf="m11/t21_glue/strip_all.txt"', '_sf="m11/t39_F1uniform/strip_F1.txt"')
    if D["dref"] != 1200:   # zgen unchanged on disk; exec'd with its reference d ~ 1200 moved to d ~ dref
        import types; zs = open("m11/t21_glue/zgen.py").read()
        for old, new in (("+1200+p+2", "+%d+p+2" % D["dref"]), ("d=1200+((c-1200)%p)", "d=%d+((c-%d)%%p)" % (D["dref"], D["dref"]))):
            assert zs.count(old) == 1, old; zs = zs.replace(old, new)
        zm = types.ModuleType("zgen"); exec(compile(zs, "zgen.py(dref)", "exec"), zm.__dict__); sys.modules["zgen"] = zm
    sys.argv = ["cert.py", "F1"]; ns = {"F1CERT": D, "__name__": "__main__"}
    exec(compile(src, "cert.py(+wall F1)", "exec"), ns)
    # ---- extra [computed], not part of the certificate: fitted fields = T32 closed forms (translates)
    import numpy as np; sys.path.insert(0, "m11/t32_F1wall"); import Fform
    h = n+2; u = np.arange(0, 2*h)[:, None] + 40*h; d = np.arange(0, 2*n*h)[None, :] + 40*n*h
    leg = ((d-u) % 2 == 0); a = (u-d)//2
    def same(f, g): return bool(((f == g) | ~leg).all())
    kF = [s for s in range(h) if same(ns["Ff"](u, d), Fform.F(a+s, d, n))]
    kL = [k for k in range(h) if same(ns["PL"](u, d), Fform.PL(a, d, n, k))]
    kR = [k for k in range(h) if same(ns["PR"](u, d), Fform.PR(a, d, n, k))]
    print("EXTRA closed forms: fitted F = T32 F(a+s) for s in", kF, "| fitted P_L = T32 P_L(kappa) for kappa in", kL,
          "| fitted P_R = T32 P_R(kappa) for kappa in", kR, "| k0 =", k0)
