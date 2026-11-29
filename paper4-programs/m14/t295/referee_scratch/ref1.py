# Referee scratch 1: independent parser + glued array X^P with growing gaps; rule check; Q-defect check; C3.
import numpy as np, re
S=(1,2,4,7,9,10,12); m=12
HP={'R':'hit_R_w27_p11_t0_b2.txt','L':'hit_L_w32_p11_t0_b5.txt','F':'hit_F_w55_p11_t0_b8.txt'}
def load(P):
    pat=np.load(f'm11/t293_SH/pat_w2_{P}.npy').astype(int)
    a0=int(open(f'm11/t293_SH/pat_w2_{P}.a0').read().strip())
    L=open('m11/t294_sat/hits/'+HP[P]).read().splitlines()
    hd=L[0]; w=int(hd.split(' w ')[1].split()[0]); t=int(hd.split(' t ')[1].split()[0])
    c0=int(hd.split('char 0 = ')[1].split()[0])
    H=np.array([[int(c) for c in l] for l in L[1:] if l.strip()])
    assert H.shape==(11,w+48)
    return pat,a0,w,t,c0,H
def build(P,ncopies,lo,hi,shifts=None):
    """rows a0-12 .. a0+10 (index i <-> a=a0-12+i), columns [lo,hi). copies at 154*i(i+1)/2."""
    pat,a0,w,t,c0,H=load(P)
    cols=np.arange(lo,hi); A=np.zeros((23,hi-lo),int)
    if shifts is None: shifts=[154*i*(i+1)//2 for i in range(ncopies)]
    for i in range(23):
        a=a0-12+i
        A[i]=pat[(a-a0)%11][cols%154]
        for T in shifts:
            b0=c0+24+T    # band only
            A[i,b0-lo:b0-lo+w]=H[(a-a0-t)%11][24:24+w]
    return A,a0,w,c0,pat
def viol(A,lo):
    """violations at rows index 12..22, columns index 12..W-12"""
    W=A.shape[1]; cols=np.arange(lo,lo+W)[12:W-12]; n=0
    for i in range(12,23):
        v=(cols%7!=0).astype(int)
        for s in S:
            v=v*(1-A[i-s,12+s:W-12+s])*(1-A[i,12-s:W-12-s])
        n+=int((v!=A[i,12:W-12]).sum())
    return n
for P in 'RLF':
    nc=8; lo=-100
    pat,a0,w,t,c0,H=load(P)
    hi=c0+24+154*(nc-1)*nc//2+w+400
    A,a0,w,c0,pat=build(P,nc,lo,hi)
    print(P,'glued 8 copies, cols',lo,hi,'violations',viol(A,lo))
    # band-only insertion equals whole-box insertion? (C2)
    a=np.arange(a0,a0+11)
    Pbox=np.array([pat[(x-a0)%11][np.arange(c0,c0+w+48)%154] for x in a])
    Hs=np.array([H[(x-a0-t)%11] for x in a])
    print('  margin mismatches',int((Pbox[:,:24]!=Hs[:,:24]).sum()+(Pbox[:,-24:]!=Hs[:,-24:]).sum()),
          'rows(r) with band==P:',[r for r in range(11) if (H[r,24:24+w]==pat[(t+r)%11][np.arange(c0+24,c0+24+w)%154]).all()])
    # Q-defects: rows a0-1..a0+10 = idx 11..22 is one strip; all strips = cyclic sets of 12 consecutive rows; since all 11 residues are in every strip, check per-row
    X=A[12:23]; beta=c0+24
    bad=[]
    for Q in range(1,401):
        # count defects of each row at columns d>=0 with d+Q < last band start (window where array is the true X^P up to copy nc-1 )
        lim=hi-lo-Q
        D=(X[:,100:lim]!=X[:,100+Q:lim+Q])   # column index 100 <-> d=0
        # defects located beyond band index 3 start
        far=beta+154*6-0
        cnt=D[:,far:].sum(axis=1)
        if cnt.max()==0: bad.append(Q)
    print('  Q in 1..400 lacking any defect beyond band 3 start in the finite window:',bad)
# negative controls: F copies at 14-multiples with gap<2m
for sh in (14,28,42,56,70,84):
    A,a0,w,c0,pat=build('F',0,2800,3500,shifts=[0,sh])
    print('F two copies shift',sh,'band gap',sh-55,'violations',viol(A,2800))
for P in 'RL':
    for sh in (77,):
        A,a0,w,c0,pat=build(P,0,2800,3500,shifts=[0,sh]); print(P,'shift 77 gap',77-w,'viol',viol(A,2800))
