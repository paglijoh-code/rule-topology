import numpy as np
from law import q_formula
N=4201; P0=np.fromfile("e1.0",np.uint8).reshape(N,N).astype(bool)
bad=0
for a in range(16, 120):
    for b in range(a, N):
        if q_formula(a,b)!=P0[a,b]:
            bad+=1
            if bad<20: print("mismatch",a,b,P0[a,b])
print("rows 16..119, b in [a,4200]: mismatches", bad)
