import numpy as np, sys
N=4201
P0=np.fromfile("e1.0",np.uint8).reshape(N,N).astype(bool)
def runs(a, B=N-1):
    bs=np.nonzero(P0[a,:B])[0]; out=[]; i=0
    while i<len(bs):
        r=bs[i]%8; j=i
        while j+1<len(bs) and bs[j+1]==bs[j]+8: j+=1
        out.append((int(bs[i]),int(bs[j]),r)); i=j+1
    return out
lo,hi=int(sys.argv[1]),int(sys.argv[2])
for a in range(lo,hi):
    R=runs(a)
    print(a, a%8, " ".join("%d-%d:%d"%x if x[1]>x[0] else "%d:%d"%(x[0],x[2]) for x in R))
