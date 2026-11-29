# Desk check of the referee's (FD_tail) witness: bulk rule on the torus Z/46 x Z/154, and strip branching.
import sys
S=[1,2,4,7,9,10,12]; M=12
rows=[l.strip() for l in open(sys.argv[1]) if not l.startswith('#') and l.strip()]
A=len(rows); D=len(rows[0]); assert all(len(r)==D for r in rows) and D%7==0
x=lambda a,d:int(rows[a%A][d%D])
bad=0
for a in range(A):
    for d in range(D):
        v=1 if d%7 else 0
        for s in S:
            v*= (1-x(a-s,d+s))*(1-x(a,d-s))
        bad+= v!=x(a,d)
print("torus",A,"x",D,"violations",bad)
strip=lambda a:tuple(rows[(a-j)%A] for j in range(M))
seen={}
for a in range(A):
    seen.setdefault(strip(a),set()).add(rows[(a+1)%A])
br=[k for k,v in seen.items() if len(v)>1]
print("distinct strips",len(seen),"strips with >1 successor row",len(br))
print("all rows 154-periodic trivially; any row 77- or 14-periodic?",[a for a in range(A) if rows[a]==rows[a][77:]+rows[a][:77]][:5])
