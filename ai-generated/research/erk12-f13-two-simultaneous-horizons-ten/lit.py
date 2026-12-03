"""Actual thirteen old and six raw strict rows, with two truly simultaneous horizons."""
from mesh import mesh,nz,close,Z,O,ar,val,I,nodal,mul
from flint import arb,arb_mat,ctx
from pathlib import Path
from os import environ
from hashlib import sha256
from itertools import combinations
from math import prod
import sys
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
ctx.prec=1200

OLDIDX=(0,7,8,9,10,11,12)
def e(D,c):return [val(a,c)for a in zip(*D,strict=True)]
def integ(D,c):return [I(a,c)for a in zip(*D,strict=True)]
def card(nodes,i):
    f=nodal(nodes[:i]+nodes[i+1:])
    d=nz(val(f,nodes[i]))
    return [u/d for u in f]
def det(a,b):return a[0]*b[1]-a[1]*b[0]
def zero(u):return close(arb(u))
def solve2(a,b,r):
    d=nz(det(a,b))
    return [(r[0]*b[1]-a[1]*r[1])/d,(a[0]*r[1]-r[0]*b[0])/d]

def front(emit=False):
    rr,h,ee=mesh()
    rho=rr[0]
    s,x,y=[v/rho for v in rr[1:]]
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
    q0=[-v for v in e(D8,s)]+[O]
    D9=update(extend(D8,9)+[[Z]*9],p,q0)
    qx=[-v for v in e(D9,x)]+[O,Z]
    qy=[-v for v in e(D9,y)]+[Z,O]
    A.extend([integ(D9,x),integ(D9,y)+[Z]])
    D11=update(update(extend(D9,11),hx,qx),hy,qy)
    D11=[[a/rho**j for a in r]for j,r in enumerate(D11)]
    A=[[rho*v for v in r]for r in A]
    old=[Z]+rr+[h,ee]
    P,Q=card(old,5),card(old,6)
    zero(I(P,h));zero(I(Q,h));zero(I(Q,ee))
    c=nz(I(P,ee))
    qh=[-v for v in e(D11,h)]+[O,Z]
    qe=[-v for v in e(D11,ee)]+[Z,O]
    A.append(integ(D11,h))
    A.append([v+c*w for v,w in zip(integ(D11,ee)+[Z],qh[:-1],strict=True)])
    D=update(update(extend(D11,13)+[[Z]*13],P,qh),Q,qe)
    q=[pad(qx,13),pad(qy,13),qh,qe]
    mu=[[Z]*4]+[[rho*I(hx,t),rho*I(hy,t),I(P,s0),I(Q,s0)]
           for t,s0 in zip([O,s,x,y],rr,strict=True)]+[[Z]*4,[Z]*4]
    for i,c,v in zip(OLDIDX,old,mu,strict=True):
        zero(sum(A[i])-c)
        for j,d in enumerate(e(D,c)):zero(d-int(i==j))
        for j,(a,b) in enumerate(zip(integ(D,c),pad(A[i],13),strict=True)):
            zero(a-b-dot(v,[t[j]for t in q]))
    assert rank(mu)>=2
    lower=[[v[0],v[1]]for v in mu]
    assert rank(lower)==2
    assert [len(r)for r in A]==list(range(13))
    assert all(any(0 not in u-v for u,v in zip(A[i],pad(A[j],i),strict=True))
               for i in range(13)for j in range(i))
    if emit:
        print("literal old rank",rank(mu),"with independent lower pair and all four primitive defects zero at 0,h,e")
        print("e physically and strictly receives the honest h row; coefficient",A[-1][-1].str(15))
        print("thirteen strict distinct original forward rows and seven literal arbitrary-column evaluations")
    return A,D,q,old,mu

MESH=(".09",".32",".56",".93","1")
def build(emit=False,mesh0=MESH,split="1/7",attach=True):
    A,D,q,old,mu=front(emit)
    h=old[-2];off=list(map(ar,mesh0))
    nodes=old+off
    assert len(off)==5 and off[-1]==O
    for a,b in combinations(nodes,2):nz(a-b)
    weights=[I(card(nodes,i))for i in range(12)]
    bw,lam=weights[:7],weights[7:]
    bw[5]-=ar(split)
    lam=lam[:4]+[ar(split),lam[4]]
    raw=off[:4]+[h,off[-1]]
    for j in range(12):zero(dot(bw,[c**j for c in old])+dot(lam,[c**j for c in raw])-O/(j+1))
    for t in lam:nz(t)
    J=[card(old,i)for i in range(7)]
    K=[ [sum(v[a]*p[k]for v,p in zip(mu,J,strict=True))for k in range(7)] for a in range(4)]
    VS=[];U=[]
    P=[card(off,i)for i in range(5)]
    for a,Q in enumerate(K):
        u=[I(mul(Q,p))/lam[i+(i==4)]for i,p in enumerate(P)]
        u=u[:4]+[Z,u[4]]
        VS.append(u)
        U.append([v-val(Q,s)for v,s in zip(u,raw,strict=True)])
        zero(U[-1][4])
        for j in range(5):zero(dot(lam,[c**j*w for c,w in zip(raw,U[-1],strict=True)])-
                               sum(b*c**j*v[a]for b,c,v in zip(bw,old,mu,strict=True)))
    if not attach:return A,D,q,old,mu,raw,bw,lam,VS,U
    T=[1-c for c in raw]
    P=[[lam[i]*V[i]for i in range(2)]for V in VS[:2]]
    pivot=nz(det(*P))
    v=[Z,Z,Z,T[3]**2/(2*nz(T[4]))]
    v[:2]=solve2(*P,[-lam[3]*v[3]*V[3]for V in VS[:2]])
    M=[[Z for i in range(6)]for j in range(6)]
    for i in range(4):M[4][i]=v[i]
    M[3][2]=(T[2]**2/2-T[4]*v[2])/nz(T[3])
    v2=[]
    for i in (2,3):
        v2.append(sum(T[j]**2*M[j][i]for j in range(5))-T[i]**3/3)
    u2=solve2(*P,[-sum(lam[i]*v2[i-2]*V[i]for i in (2,3))for V in VS[:2]])
    for i in (0,1):
        r=[T[i]**2/2-T[4]*v[i],T[i]**3/3+u2[i]-T[4]**2*v[i]]
        M[2][i],M[3][i]=solve2([T[2],T[3]],[T[2]**2,T[3]**2],r)
    for i in range(5):M[5][i]=T[i]-sum(M[j][i]for j in range(5))
    B=[[u*lam[i]/lam[j]for i,u in enumerate(row)]for j,row in enumerate(M)]
    d=[Z]*4+[-lam[4]*T[4]**2/2,Z]
    e2=[sum(lam[j]*T[j]**2*B[j][i]for j in range(6))-lam[i]*T[i]**3/3 for i in range(6)]
    ret=[d[4]*B[4][i]for i in range(6)]
    for i in range(6):
        zero(sum(lam[j]*B[j][i]for j in range(6))-lam[i]*T[i])
        zero(sum(lam[j]*T[j]*B[j][i]for j in range(6))-lam[i]*T[i]**2/2-d[i])
    for v in VS[:2]:
        zero(dot(d,v));zero(dot(e2,v));zero(dot(ret,v))
    for i,c in enumerate(raw):
        row=[a-sum(B[i][j]*val(v,raw[j])for j in range(i))
            +sum(U[k][i]*q[k][l]for k in range(4))
            for l,(a,v) in enumerate(zip(integ(D,c),zip(*D,strict=True),strict=True))]
        A.append(row+B[i][:i])
        zero(sum(A[-1])-c)
    b=[Z]*13
    for i,w in zip(OLDIDX,bw,strict=True):b[i]=w
    b+=lam
    assert [len(r)for r in A]==list(range(19))
    assert all(any(0 not in u-v for u,v in zip(A[i],pad(A[j],i),strict=True))
               for i in range(19)for j in range(i))
    if emit:
        print("12 scalar moments; both earlier actual lower-pair transport pivots",pivot.str(14))
        print("pure second deviation supported only at h; true lower size-seven returns paid")
        print("nineteen distinct strict physical rows; no merge at h")
    return A,b,(D,q,old,mu,raw,lam,VS,U,B)
if __name__=="__main__":build(True)
