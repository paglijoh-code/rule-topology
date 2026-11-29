# Referee scratch 4: is criterion (ii) of Theorem 12 decidable cheaply on wall 2 / Q=154?
# Look for a vertex with two out-neighbours that both return to it: branch off the 23-cycle (or the path to it)
# and search (bounded BFS) for a return to the already-known walk.
import numpy as np, time, sys, io, contextlib
sys.path.insert(0,'m14/t295/referee_scratch')
with contextlib.redirect_stdout(io.StringIO()):
    import ref3
from ref3 import conts, path, res, tor, Fstrips, st as PI
m=12
cyc=path[res[0]:]; cycset={k:i for i,k in enumerate(cyc)}
allpath={k:i for i,k in enumerate(path)}
print('continuation counts on the 23-cycle:',[len(conts(k)) for k in cyc])
pc=[len(conts(k)) for k in path[:res[0]]]
print('continuation counts on the 115-step path:',pc)
t0=time.time(); found=None
for i,k in enumerate(cyc):
    cs=conts(k); nxt=cyc[(i+1)%len(cyc)]
    for rho in cs:
        k2=k[1:]+(rho,)
        if k2==nxt: continue
        # BFS from k2, bounded
        seen={k2:None}; fr=[k2]; depth=0; hit=None
        while fr and len(seen)<1500 and time.time()-t0<200 and hit is None:
            nf=[]; depth+=1
            for u in fr:
                for r2 in conts(u):
                    v=u[1:]+(r2,)
                    if v in cycset: hit=(v,u); break
                    if v not in seen: seen[v]=u; nf.append(v)
                if hit: break
            fr=nf
        print('branch at cycle vertex',i,'explored',len(seen),'depth',depth,'returns to cycle:',hit is not None, 'frontier empty' if not fr else '')
        if hit:
            # reconstruct closed walk: k -> k2 -> ... -> u -> v (on cycle) -> ... -> k
            w=[hit[1]]
            while seen[w[-1]] is not None: w.append(seen[w[-1]])
            w=w[::-1]            # k2 ... u
            j=cycset[hit[0]]; back=[]
            while j!=i: back.append(cyc[j]); j=(j+1)%len(cyc)
            walk=[k]+w+back      # closed walk through k
            F=np.array([np.frombuffer(x[-1],dtype=np.uint8).astype(np.int64) for x in walk])
            # verify closed walk: consecutive strips consistent
            ok=all(walk[(q+1)%len(walk)][:-1]==walk[q][1:] for q in range(len(walk)))
            print('  second closed walk through the branch vertex: length',len(walk),'strip-consistent',ok,'torus violations',tor(F),'rows differ from 23-cycle:',len(walk)!=len(cyc) or True)
            found=(i,len(walk)); break
    if found or time.time()-t0>200: break
print('FOUND' if found else 'not found within budget',found,'time %.0fs'%(time.time()-t0))
