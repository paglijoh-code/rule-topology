"""emit223.py n QLO QHI : exploration. Emitted label at the boundary block J=0, row tau, arranged as
tau - a_f + N - 1 = h q + sigma (one line per q, sigma = 0..h-1). X = non-comb, shown as X(m,f): nearest comb C(m), flipped residue f."""
import sys; sys.path.insert(0,"m11/t217_tiles"); from tiles217 import *
n=int(sys.argv[1]); qlo=int(sys.argv[2]); qhi=int(sys.argv[3]); h=n+2; N=(n-1)//2
D,G=getZ(n); Z=G["Z"]; Uk=D["Uk"]; Ue=D["Ue"]; W=D["W"]; b0=D["beta0"]
a_lo=(Uk-W)//2; a_hi=Ue//2+1; JM=W//n
Lab,Code=labfield(Z,Uk,n,a_lo,a_hi,JM)
ev=events(Lab,a_lo); af=[e for e in ev if e[1]==0 and e[2]==N][0][0]
CM=combs(n); w=(1<<np.arange(n,dtype=np.int64)); cc=(CM*w[None,:]).sum(1)
print("n",n,"a_f",af,"2a_f-b0",2*af-b0,"rows",a_lo,a_hi)
for q in range(qlo,qhi+1):
    out=[]
    for s in range(h):
        t=af-N+1+h*q+s
        if not (a_lo<=t<a_hi): out.append("  ."); continue
        m=Lab[t-a_lo,0]
        if m==-99:
            c=int(Code[t-a_lo,0]); dist=[bin(c^int(x)).count("1") for x in cc]; mi=int(np.argmin(dist))
            fl=[r for r in range(n) if ((c^int(cc[mi]))>>r)&1]; out.append(" X(%d,%s)"%(mi-3,",".join(map(str,fl))))
        else: out.append("%3d"%m)
    print("q=%3d"%q," ".join(out))
