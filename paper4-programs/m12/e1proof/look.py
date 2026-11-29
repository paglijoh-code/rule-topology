import numpy as np, sys
N=4201
P=[np.fromfile("e1.%d"%i,np.uint8).reshape(N,N).astype(bool) for i in range(3)]
P0,P1,P2=P
# P1 8-periodic?
ref=P1[:8,:8]; T=np.tile(ref,(N//8+1,N//8+1))[:N,:N]; print("P1 == 8x8 tile:", (T==P1).all())
np.save("/dev/null",ref) if False else None
print("P1 tile:"); [print("".join("#" if x else "." for x in r)) for r in ref]
# P0 rows 0..40 first 64 cols
for a in range(48): print("%2d "%a+"".join("#" if x else "." for x in P0[a,:96]))
