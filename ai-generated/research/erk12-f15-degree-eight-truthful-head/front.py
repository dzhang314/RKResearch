"""F15: original physical old rows, not a scalar-only mesh."""
from geometry import mesh,ar,nz,zr,val,I,nodal,mul,Z0,ONE
from flint import ctx
from pathlib import Path
from os import environ
from hashlib import sha256
import sys

ctx.prec=1400
P=Path(__file__).resolve().parent
R=Path(environ.get("RK_RESEARCH_DIR",P.parent))
BASE=R/"erk12-f13-true-jacobi-delayed-ten"
m=(BASE/"MANIFEST.sha256").read_bytes()
assert sha256(m).hexdigest()=="c71628961103785fbd1bc281edb4a7903f47f3f04eabe6b34ec6a827a1ebb5bd"
for line in m.decode().splitlines():
    h,n=line.split()
    assert sha256((BASE/n).read_bytes()).hexdigest()==h
sys.path.insert(0,str(BASE))
from physical import read_open,rank,extend,update,pad,dot
sys.path.pop(0)
ctx.prec=1400
OLDIDX=(0,7,8,9,10,11,12,13,14)
Z,O=Z0,ONE

def ev(D,c):return [val(a,c)for a in zip(*D,strict=True)]
def integ(D,c):return [I(a,c)for a in zip(*D,strict=True)]
def card(nodes,i):
    f=nodal(nodes[:i]+nodes[i+1:])
    v=nz(val(f,nodes[i]))
    return [u/v for u in f]
def det(a,b):return a[0]*b[1]-a[1]*b[0]

def front(emit=False,extra=None,tap=None):
    rough,horizons=mesh()
    rho=rough[0]
    s,x,y=[v/rho for v in rough[1:]]
    a,w,b=ar("2/3"),ar("625/648"),ar("4/5")
    K3=nodal([Z,O,s])
    L=[val(K3,a)*a**j-w*val(K3,b)*b**j for j in range(3)]
    k=max(range(3),key=lambda j:abs(float(L[j].mid())))
    H=[mul(K3,[int(i==j)-int(k==i)*L[j]/nz(L[k])for i in range(3)])
       for j in range(3)if j!=k]
    vx,vy=([val(f,t)for f in H]for t in (x,y))
    d=nz(det(vx,vy))
    hx=[(vy[1]*f-vy[0]*g)/d for f,g in zip(*H,strict=True)]
    hy=[(-vx[1]*f+vx[0]*g)/d for f,g in zip(*H,strict=True)]
    A,D8=read_open()
    a0=(2*s/27-ar("32/405"))/nz((s-2)/27)
    p=nodal([Z,Z,O,O,s,a0])
    p=[(j+1)*v for j,v in enumerate(p[1:])]
    p=[v/nz(val(p,s))for v in p]
    A.append(integ(D8,s))
    q0=[-v for v in ev(D8,s)]+[O]
    D9=update(extend(D8,9)+[[Z]*9],p,q0)
    qx=[-v for v in ev(D9,x)]+[O,Z]
    qy=[-v for v in ev(D9,y)]+[Z,O]
    A.extend([integ(D9,x),integ(D9,y)+[Z]])
    if tap is not None: A[-1]=[a+tap*b/rho for a,b in zip(A[-1],qx[:-1],strict=True)]
    D11=update(update(extend(D9,11),hx,qx),hy,qy)
    D11=[[a/rho**j for a in r]for j,r in enumerate(D11)]
    A=[[rho*v for v in r]for r in A]
    old=[Z]+rough+horizons
    P=[card(old,i)for i in range(5,9)]
    qq=[[-v for v in ev(D11,c)]+[O if i==j else Z for j in range(4)]
         for i,c in enumerate(horizons)]
    C=[[I(p,c)for p in P]for c in horizons]
    for i in range(1,4):
        for j in range(i,4):zr(C[i][j])
    D=extend(D11,15)+[[Z]*15 for _ in range(3)]
    for i in range(4):
        row=integ(D11,horizons[i])+[Z]*i
        for j in range(i):
            row=[a+C[i][j]*b for a,b in zip(row,qq[j][:11+i],strict=True)]
        if i==0 and extra is not None:
            row=[u+extra[0]*v+extra[1]*w for u,v,w in zip(row,qx,qy,strict=True)]
        A.append(row)
        D=update(D,P[i],qq[i])
    q=[pad(qx,15),pad(qy,15)]+qq
    mu=[[Z]*6]+[[rho*I(hx,t),rho*I(hy,t)]+[I(P0,c)for P0 in P]
                 for t,c in zip([O,s,x,y],rough,strict=True)]
    if tap is not None:mu[4][0]-=tap
    mu+=[([Z,Z]if extra is None else [-u for u in extra])+C[0]]+[[Z]*6 for _ in range(3)]
    for i,c,v in zip(OLDIDX,old,mu,strict=True):
        zr(sum(A[i])-c)
        for j,u in enumerate(ev(D,c)):zr(u-int(i==j))
        for j,(a,b) in enumerate(zip(integ(D,c),pad(A[i],15),strict=True)):
            zr(a-b-dot(v,[t[j]for t in q]))
    assert all(0 not in C[i][i-1]for i in range(1,4))
    assert rank([[v[0],v[1]]for v in mu])==2
    assert [len(r)for r in A]==list(range(15))
    assert all(any(0 not in u-v for u,v in zip(A[i],pad(A[j],i),strict=True))
               for i in range(15)for j in range(i))
    if emit:
        print("fifteen distinct strict physical rows, nine literal arbitrary-column evaluations")
        print("all six e/z/w self/future taps zero; actual immediate previous taps",*[C[i][i-1].str(18)for i in range(1,4)])
        print("rough h nonzero high covector",*[u.str(16)for u in C[0]],"; full old defect rank",rank(mu))
    return A,D,q,old,mu
if __name__=="__main__":front(True)
