# Referee scratch 5: write and verify directly a witness for criterion (ii) of Theorem 12 (wall 2, Q=154).
# Reuses ref4's search, then checks the result with code that does not use the graph: plain rule (B) on a torus.
import numpy as np, sys, io, contextlib
sys.path.insert(0,'m14/t295/referee_scratch')
with contextlib.redirect_stdout(io.StringIO()):
    import ref4
from ref4 import cyc, walk, found
S=(1,2,4,7,9,10,12); m=12; Q=154
i=found[0]
rows=lambda W:[np.frombuffer(x[-1],dtype=np.uint8).astype(np.int64) for x in W]
C1=cyc[i:]+cyc[:i]            # closed walk 1 starting at branch vertex k
C2=walk                       # closed walk 2 starting at k
assert C1[0]==C2[0] and C1[1]!=C2[1]
A=np.array(rows(C1[1:]+C1[:1])+rows(C2[1:]+C2[:1]))   # rows after k along C1 (ending with k's last row), then along C2
open('m14/t295/referee_scratch/witness_fdtail_w2_Q154.txt','w').write(
 '# 46 x 154 field, periods (46,0),(0,154) in (a,d); column index = d mod 154; rows 0-22 = closed walk C1, rows 23-45 = C2\n'+
 '\n'.join(''.join(map(str,r)) for r in A)+'\n')
# ---- independent verification from the text file
L=[l for l in open('m14/t295/referee_scratch/witness_fdtail_w2_Q154.txt').read().splitlines() if l[0]!='#']
F=np.array([[int(c) for c in l] for l in L]); T,Qq=F.shape
bad=0
for a in range(T):
    for d in range(Qq):
        v=1 if d%7 else 0
        for s in S: v*=(1-F[(a-s)%T][(d+s)%Qq])*(1-F[a][(d-s)%Qq])
        bad+=int(v!=F[a][d])
print('field',F.shape,'rule violations (plain loops, torus)',bad)
strip=lambda a:tuple(F[(a-k)%T].tobytes() for k in range(m))
conf=[(a,b) for a in range(T) for b in range(a+1,T) if strip(a)==strip(b) and (F[(a+1)%T]!=F[(b+1)%T]).any()]
print('pairs of rows (a,b) with equal 12-row strips and different next row:',conf)
print('least a-period:',min(k for k in range(1,T+1) if T%k==0 and (np.roll(F,-k,axis=0)==F).all()),
      ' least d-period:',min(k for k in range(1,Qq+1) if Qq%k==0 and (np.roll(F,-k,axis=1)==F).all()))
print('rows in which C1 and C2 differ:',int(((F[:23]!=F[23:]).any(axis=1)).sum()),'of 23; density of 1s',F.mean().round(4))
