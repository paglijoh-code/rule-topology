# Referee scratch 2: (a) independent C5 (sync length, and that the common window is P's); (b) F: does it ever sync;
# (c) Theorem 8 simulation: strip map with mirror cells from X^P's strip.
import numpy as np, sys
sys.path.insert(0,'m14/t295/referee_scratch')
S=(1,2,4,7,9,10,12); m=12
def sync(P):
    pat=np.load(f'm11/t293_SH/pat_w2_{P}.npy').astype(np.int64)
    N=4096; worst=0; where=None; never=[]; wrong=0
    init=((np.arange(N)[:,None]>>np.arange(m))&1).astype(np.int64)  # col k <-> column c-m+k
    for r in range(11):          # row phase: new row is pat row r
        for c in range(154):
            W=init.copy(); j=0; first=None
            for j in range(1,154*40+1):
                d=c+j-1
                v=np.full(N,int(d%7!=0),np.int64)
                for s in S:
                    v=v*(1-W[:,m-s])*(1-pat[(r-s)%11,(d+s)%154])
                W=np.concatenate([W[:,1:],v[:,None]],1)
                if (W==W[0]).all(): first=j; break
                if j%154==0:
                    # image set at same column phase; stop if stable (permutation on image => never syncs)
                    img={tuple(x) for x in W}
                    if j>154 and img==prev and len(img)>1: break
                    prev=img
            if first is None: never.append((r,c,len(img)))
            else:
                if first>worst: worst=first; where=(r,c)
                # common window equals P's window on [c+first-m, c+first)
                pw=pat[r,(np.arange(c+first-m,c+first))%154]
                wrong+=int((W[0]!=pw).any())
    print(P,'max sync',worst,'at',where,'never-sync starts',len(never),'row phases',sorted({x[0] for x in never}),
          'image sizes',sorted({x[2] for x in never}),'common window != P:',wrong)
for P in 'RLF': sync(P)

from ref1 import build, load
def thm8(P,nrows=150,nc=8):
    pat,a0,w,t,c0,H=load(P)
    hi=c0+24+154*(nc-1)*nc//2+w+300
    # true array rows a0-11 .. a0+nrows
    def truerow(a):
        cols=np.arange(0,hi); r=pat[(a-a0)%11][cols%154].copy()
        for i in range(nc):
            b0=c0+24+154*i*(i+1)//2; r[b0:b0+w]=H[(a-a0-t)%11][24:24+w]
        return r
    rows={a:truerow(a) for a in range(a0-11,a0+1)}
    es=[]
    for a in range(a0+1,a0+1+nrows):
        L=hi-12*(a-a0)        # valid columns [0,L)
        y=np.zeros(hi,np.int64)
        g=np.ones(L,np.int64)
        for s in S: g*=1-rows[a-s][s:s+L]
        for d in range(L):
            if d%7==0 or g[d]==0: continue
            v=1
            for s in S:
                if s<=d: v*=1-y[d-s]
                else: v*=1-rows[a+d-s][s-d]     # mirror cell
                if v==0: break
            y[d]=v
        rows[a]=y
        tr=truerow(a); diff=np.nonzero(y[:L]!=tr[:L])[0]
        es.append(int(diff.max())+1 if len(diff) else 0)
    print(P,'thm8 sim: e(a) for rows a0+1.. :',es[:12],'...',es[-5:],'max',max(es),'valid cols at end',L,'bands start',[c0+24+154*i*(i+1)//2 for i in range(nc)])
for P in 'RLF': thm8(P)
