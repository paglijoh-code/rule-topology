import os, numpy as np
H = os.path.dirname(os.path.abspath(__file__))
for n,A,B in ((9,200000,45),(15,150000,120),(21,100000,231)):
    pre=np.load(os.path.join(H, "pre%d_%d.npy"%(n,A))).astype(np.int64);M=np.maximum.accumulate(pre)
    st=np.load(os.path.join(H, "starts%d.npy"%n)); print("n",n,"round starts:",st.tolist()); print("lengths:",np.diff(st).tolist())
    w=[(int((M[st[k]:st[k+1]]-B*k).min()),int((M[st[k]:st[k+1]]-B*k).max())) for k in range(len(st)-1)]
    print("M-Bk (min,max) per round k=0..:",w[:6],"...; k>=2 distinct:",sorted(set(w[2:])))
    # sawtooth of M^2/a
    a=np.arange(1000,len(M)); r=M[a]**2/a
    print("M^2/a over a>=%d: min %.2f max %.2f; over a>=N/2: min %.2f max %.2f"%(1000,r.min(),r.max(),(M[len(M)//2:]**2/np.arange(len(M)//2,len(M))).min(),(M[len(M)//2:]**2/np.arange(len(M)//2,len(M))).max()))
