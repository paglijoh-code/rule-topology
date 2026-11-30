"""tiles217.py n [json overrides] : block-label field of the whole cert window of F1 at n and its K-shift event structure.
Block (a,J): d in [nJ, nJ+n), u = 2a+d. Label = comb index m (Fform.comb) or -99 (not a comb). K = J-a.
Event: L(a+1,J+1) != L(a,J) (both blocks inside the window). Prints, per tile region (B_b, B_e, rest), counts and event runs.
Run: nice .venv/bin/python -I m11/t217_tiles/tiles217.py 17 [full]"""
import sys, os, time, json, numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from lib217 import *
def labfield(Z,Uk,n,a_lo,a_hi,JM):
    """Lab[a-a_lo,J] (comb label / -99 / -98 outside window), code array of bits."""
    CM=combs(n); w=(1<<np.arange(n,dtype=np.int64))
    ccode=(CM*w[None,:]).sum(1); order=np.argsort(ccode); cs=ccode[order]; clab=(np.arange(CM.shape[0])-3)[order]
    r=np.arange(n)[None,:]; Jv=np.arange(JM)[:,None]; d=n*Jv+r
    H,W=Z.shape; Lab=np.full((a_hi-a_lo,JM),-98,np.int32); Code=np.zeros((a_hi-a_lo,JM),np.int64)
    okJ=(n*(np.arange(JM)+1)<=W)
    for ia in range(a_hi-a_lo):
        a=a_lo+ia; u=2*a+d-Uk
        ok=okJ&(u[:,0]>=0)&(u[:,-1]<H)
        if not ok.any(): continue
        idx=np.nonzero(ok)[0]
        bits=Z[u[idx],d[idx]]; code=(bits*w[None,:]).sum(1)
        pos=np.searchsorted(cs,code); pos=np.minimum(pos,len(cs)-1); hit=cs[pos]==code
        Lab[ia,idx]=np.where(hit,clab[pos],-99); Code[ia,idx]=code
    return Lab,Code
def events(Lab,a_lo):
    """runs of K-shift violations: list of (a,J0,len,old0,new0,oldl,newl)"""
    runs=[]
    for ia in range(Lab.shape[0]-1):
        x=Lab[ia,:-1]; y=Lab[ia+1,1:]
        bad=(x!=y)&(x!=-98)&(y!=-98)
        if not bad.any(): continue
        J=0; nb=len(bad)
        while J<nb:
            if bad[J]:
                j2=J
                while j2+1<nb and bad[j2+1]: j2+=1
                runs.append((a_lo+ia,J,j2-J+1,int(x[J]),int(y[J]),int(x[j2]),int(y[j2]))); J=j2+1
            else: J+=1
    return runs
if __name__=="__main__":
    n=int(sys.argv[1]); ov=json.loads(sys.argv[2]) if len(sys.argv)>2 and sys.argv[2]!="-" else {}
    t=time.time(); D,G=getZ(n,**ov); Z=G["Z"]; Uk=D["Uk"]; Ue=D["Ue"]; W=D["W"]
    h=n+2; N=(n-1)//2; p=n*N; b0=D["beta0"]; T0=D["T0"]; hb=D["hb"]; wb=D["wb"]
    print("n",n,"Z",Z.shape,"gen time %.1f"%(time.time()-t),"b0",b0,"T0",T0,"hb",hb,"wb",wb,"W",W,"Uk,Ue",Uk,Ue)
    a_lo=(Uk-W)//2; a_hi=Ue//2+1; JM=W//n
    Lab,Code=labfield(Z,Uk,n,a_lo,a_hi,JM)
    print("label field",Lab.shape,"time %.1f"%(time.time()-t))
    inwin=(Lab!=-98); nX=int((Lab==-99).sum()); print("blocks in window",int(inwin.sum()),"comb",int((Lab>=-3).sum()),"X(non-comb)",nX)
    A=np.arange(a_lo,a_hi)[:,None]; Jg=np.arange(JM)[None,:]
    U=2*A+n*Jg
    # tile regions in u (block centre u) and d
    e0=(b0+(b0+T0))/2; he=D["he"]; we=D["we"]; E0=n/(n+2)*(e0-b0)
    Bb=(np.abs(U+n/2-b0)<=hb)&(n*Jg<=wb); Be=(np.abs(U+n/2-e0)<=he)&(n*Jg>=E0-we)
    print("blocks in B_b %d, in B_e %d; X in B_b %d, X in B_e %d"%((Bb&inwin).sum(),(Be&inwin).sum(),((Lab==-99)&Bb).sum(),((Lab==-99)&Be).sum()))
    ev=events(Lab,a_lo); print("event runs total",len(ev),"time %.1f"%(time.time()-t))
    sel=lambda M:[e for e in ev if M[e[0]-a_lo,e[1]]]
    evb=sel(Bb); eve=sel(Be); print("event runs in B_b",len(evb),"in B_e",len(eve))
    if len(sys.argv)>3: json.dump(dict(n=n,evb=evb,eve=eve),open(sys.argv[3],"w"))
    for nm,E in (("B_b",evb),("B_e",eve)):
        print("---",nm,"runs: a, J0, len, first old->new, last old->new")
        for e in E[:int(40)]: print(e)
    import resource; print("total time %.1f s, maxrss %.2f GB"%(time.time()-t, resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e9))
