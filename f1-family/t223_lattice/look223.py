"""look223.py n a_from a_to Jmax : exploration. Print the block-label field of the cert window (tiles217.labfield)
rows a_from..a_to, J = 0..Jmax, one char-pair per block: label (or XX non-comb), and a phase tag:
 L = matches P_L(K-kL), R = P_R(K-kR), F = F, . = none (K = J-a)."""
import sys; sys.path.insert(0,"m11/t217_tiles"); from tiles217 import *
import Fform
n=int(sys.argv[1]); a0=int(sys.argv[2]); a1=int(sys.argv[3]); JM=int(sys.argv[4])
D,G=getZ(n); Z=G["Z"]; Uk=D["Uk"]; W=D["W"]; b0=D["beta0"]
Lab,Code=labfield(Z,Uk,n,a0,a1+1,JM)
print("n",n,"b0",b0,"b0/2",b0/2)
for ia,a in enumerate(range(a0,a1+1)):
    s=[]
    for J in range(JM):
        m=Lab[ia,J]
        if m==-98: s.append("  ..  "); continue
        if m==-99: s.append("  XX  "); continue
        K=J-a
        t=""
        t+= "F" if Fform.F_label(np.array(a),np.array(J),n)==m else ""
        s.append("%3d%-3s"%(m,t))
    print("%6d %+7.1f K0=%4d |"%(a,a-b0/2,(-a)%(n+2))+"".join(s))
