"""Independent actual first-unshared fourth compatibility on the exact terminal root."""
from pathlib import Path
import sys,os
from math import prod
from hashlib import sha256
s=Path(os.environ.get("RK_CONTACT",str(Path(__file__).resolve().parent.parent/"erk12-f8-two-old-eleven-scalar-terminal-contact")))
assert sha256((s/"MANIFEST.sha256").read_bytes()).hexdigest()=="e7077fd69f85e46b46b2551438f2676fd8c9d9c196f58f5324836063caefeb58"
for row in (s/"MANIFEST.sha256").read_text().splitlines():
    h,k=row.split()
    assert sha256((s/k).read_bytes()).hexdigest()==h
sys.path.insert(0,str(s))
from physical import p,ys,pp,dd,Y4,s,u,t,r,free,nd,ev,solve,aQ,o,z,ip,mul,gys,J,yf,tau

qz=nd(Y4)
def cubic(W):
    L=[z]*4
    for i,y in enumerate(Y4):
        b=nd(x for j,x in enumerate(Y4)if j!=i)
        q=W[i]/ev(b,y)
        for j,v in enumerate(b):L[j]+=q*v
    return L+[z]
qd=cubic([z,dd[0],dd[3],dd[4]])
qp=cubic([z,pp[0],pp[3],pp[4]])
basis=(qz,qd,qp)
Ds=[ev(qz,s),ev(qd,s)-dd[1],ev(qp,s)-pp[1]]
Du=[ev(qz,u),ev(qd,u)-dd[2],ev(qp,u)-pp[2]]
cross=[Ds[1]*Du[2]-Ds[2]*Du[1],Ds[2]*Du[0]-Ds[0]*Du[2],Ds[0]*Du[1]-Ds[1]*Du[0]]
assert any(0 not in b for b in cross)
f=[sum(a*b for a,b in zip(cross,q))for q in zip(*basis)]
assert any(0 not in q for q in f)
F=[v*tau**j for j,v in enumerate(ip(f))]
Y=list(yf[:5])
E=[g*ev(F,y)for g,y in zip(gys[:5],Y)]
lag=[nd(x for j,x in enumerate(Y[:4])if j!=i)for i in range(4)]
A=[(g/ev(L,y),L)for g,L,y in zip(E,lag,Y[:4])]
assert 0 in E[4]-sum(g*ev(v,Y[4])for g,v in A)
sgn=[]
for k in (5,8,9,10):
    v=yf[k]
    L=nd(y for j,y in enumerate(yf)if j not in (0,1,2,3,4,k))
    g=J(mul(F,L))
    H=(gys[k]*ev(F,v)-sum(c*ev(p,v)for c,p in A))/prod(v-y for y in Y)
    assert abs(g-H)<aQ("1e-43") and 0 in g-H
    assert 0 not in g
    sgn.append(1 if g>0 else -1)
    print("actual first unshared",k,"six-node quartic defect sign",sgn[-1])
assert sgn==[-1,-1,1,-1]
print("all four actual first unshared rows fail at this fixed terminal mesh",sgn)
