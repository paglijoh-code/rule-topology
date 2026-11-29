# Referee scratch 3: partial independent look at C6. Strip = F rows (new row phase 3 next). Find the 154-periodic
# continuations, follow the non-F one by DFS in G_154 until a cycle; torus-check the cycle; note whether an F strip is met.
import numpy as np, time
S=(1,2,4,7,9,10,12); m=12; Q=154
pat=np.load('m11/t293_SH/pat_w2_F.npy').astype(np.int64)
init=((np.arange(4096)[:,None]>>np.arange(m))&1).astype(np.int64)
def step_period(W,g):
    cols=[]
    for d in range(Q):
        v=np.full(len(W),g[d],np.int64)
        for s in S: v=v*(1-W[:,m-s])
        W=np.concatenate([W[:,1:],v[:,None]],1); cols.append(v)
    return W,np.array(cols).T
def conts(strip):
    """strip: tuple of 12 rows (bytes) oldest first; returns list of new rows (bytes), each 154-periodic"""
    rows=[np.frombuffer(r,dtype=np.uint8).astype(np.int64) for r in strip]
    d=np.arange(Q); g=(d%7!=0).astype(np.int64)
    for s in S: g=g*(1-rows[m-s][(d+s)%Q])     # row s above the new one
    W=init
    for _ in range(3): W,_c=step_period(W,g)   # window = columns [-m,0) mod Q after whole periods
    U=np.unique(W,axis=0)
    W2,C=step_period(U,g)
    out=[]
    for i in range(len(U)):
        if (W2[i]==U[i]).all(): out.append(C[i].astype(np.uint8).tobytes())
    return out
def tor(F):
    want=np.ones_like(F); want[:,np.arange(Q)%7==0]=0
    for s in S:
        want&=1-np.roll(np.roll(F,s,axis=0),-s,axis=1); want&=1-np.roll(F,s,axis=1)
    return int((want!=F).sum())
print('F torus violations',tor(pat))
Fstrips={tuple(pat[(r-m+1+k)%11].astype(np.uint8).tobytes() for k in range(m)) for r in range(11)}
branch=[]
for r in range(11):   # strip whose last row is pat[r]; next row phase r+1
    st=tuple(pat[(r-m+1+k)%11].astype(np.uint8).tobytes() for k in range(m))
    c=conts(st); nxt=pat[(r+1)%11].astype(np.uint8).tobytes()
    assert nxt in c
    print('last row phase',r,'continuations',len(c))
    if len(c)>1: branch.append((st,[x for x in c if x!=nxt]))
st,alts=branch[0]; assert len(branch)==1 and len(alts)==1
start=st[1:]+(alts[0],)
t0=time.time(); path=[start]; pos={start:0}; it=[iter(conts(start))]; dead=set(); n=0; res=None; metF=False
while path and time.time()-t0<240:
    try: rho=next(it[-1])
    except StopIteration:
        dd=path.pop(); del pos[dd]; dead.add(dd); it.pop(); continue
    k2=path[-1][1:]+(rho,); n+=1
    if k2 in Fstrips: metF=True; print('an F strip is an out-neighbour at depth',len(path)); continue
    if k2 in pos: res=(pos[k2],len(path)-pos[k2]); break
    if k2 in dead: continue
    pos[k2]=len(path); path.append(k2); it.append(iter(conts(k2)))
print('edges examined',n,'dead',len(dead),'result (steps_to, cycle_len)',res,'met F strip',metF,'time %.0fs'%(time.time()-t0))
if res:
    cyc=path[res[0]:]; F=np.array([np.frombuffer(k[-1],dtype=np.uint8).astype(np.int64) for k in cyc])
    print('cycle torus violations',tor(F),'cycle shape',F.shape)
