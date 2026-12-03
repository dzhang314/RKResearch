"""Actual thirteen old and six raw strict rows, with two truly simultaneous horizons."""
from mesh import mesh,nz,zero,Z,O,ar,val,I,nodal,mul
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

OLDIDX=(0,7,8,9,10,11,12,13)
def e(D,c):return [val(a,c)for a in zip(*D,strict=True)]
def integ(D,c):return [I(a,c)for a in zip(*D,strict=True)]
def card(nodes,i):
    f=nodal(nodes[:i]+nodes[i+1:])
    d=nz(val(f,nodes[i]))
    return [u/d for u in f]
def det(a,b):return a[0]*b[1]-a[1]*b[0]
def solve2(a,b,r):
    d=nz(det(a,b))
    return [(r[0]*b[1]-a[1]*r[1])/d,(a[0]*r[1]-r[0]*b[0])/d]

def front(emit=False,choice=0):
    rr,h,ee,z=mesh(choice=choice)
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
    old=[Z]+rr+[h,ee,z]
    Q=[card(old,i)for i in (5,6,7)]
    qq=[[-v for v in e(D11,c)]+[O if i==j else Z for j in range(3)]
         for i,c in enumerate((h,ee,z))]
    C=[[I(p,c)for p in Q]for c in (h,ee,z)]
    for i,j in [(1,1),(1,2),(2,2)]:zero(C[i][j])
    assert any(0 not in a for a in C[0])
    c1,c2=[nz(C[i][i-1])for i in (1,2)]
    A.append(integ(D11,h))
    A.append([v+C[1][0]*qq[0][j]for j,v in enumerate(integ(D11,ee)+[Z])])
    A.append([v+C[2][0]*qq[0][j]+C[2][1]*qq[1][j]for j,v in enumerate(integ(D11,z)+[Z,Z])])
    D=extend(D11,14)+[[Z]*14,[Z]*14]
    for k in range(3):D=update(D,Q[k],qq[k])
    q=[pad(qx,14),pad(qy,14)]+qq
    mu=[[Z]*5]+[[rho*I(hx,t),rho*I(hy,t)]+[I(P,c)for P in Q]
                 for t,c in zip([O,s,x,y],rr,strict=True)]
    mu+=[[Z,Z]+C[0]]+[[Z]*5,[Z]*5]
    for i,c,v in zip(OLDIDX,old,mu,strict=True):
        zero(sum(A[i])-c)
        for j,u in enumerate(e(D,c)):zero(u-int(i==j))
        for j,(a,b) in enumerate(zip(integ(D,c),pad(A[i],14),strict=True)):
            zero(a-b-dot(v,[t[j]for t in q]))
    assert rank([[v[0],v[1]]for v in mu])==2
    assert [len(r)for r in A]==list(range(14))
    assert all(any(0 not in u-v for u,v in zip(A[i],pad(A[j],i),strict=True))
               for i in range(14)for j in range(i))
    if emit:
        print("fourteen strict old rows, eight literal evaluations; original primitive rank",rank(mu))
        print("both actual truthful e/z recipient taps",c1.str(13),c2.str(13))
        print("first h has nonzero higher primitive coefficients",*[u.str(11)for u in C[0]])
    return A,D,q,old,mu

def build(emit=False,c0=".91",a0=".052",mass="1/7",choice=0):
    A,D,q,old,mu=front(emit,choice)
    cp=ar(c0);ap=ar(a0);T2=O-cp
    J=[card(old,i)for i in range(8)]
    L=[[sum(v[a]*p[k]for v,p in zip(mu,J,strict=True))for k in range(8)]
       for a in range(5)]
    S=[ [I([Z]*i+mul([-O,O],p))for p in L[:2]]for i in range(3)]
    G=[det(S[2],S[1]),-det(S[2],S[0]),det(S[1],S[0])]
    g=val(G,O)
    T1=T2*nz(g)/nz(T2*T2*G[2]+2*val(G,cp))
    bp=O-T1
    off=[ap,bp,cp,O];raw=off[:3]+[old[-2],O]
    nodes=old+off
    for u,v in combinations(nodes,2):nz(u-v)
    ws=[I(card(nodes,i))for i in range(12)]
    wb,lam=ws[:8],ws[8:]
    split=ar(mass);wb[-2]-=split
    lam=lam[:3]+[split,lam[3]]
    for w in lam:nz(w)
    for j in range(12):zero(dot(wb,[c**j for c in old])+dot(lam,[c**j for c in raw])-O/(j+1))
    V=[];U=[]
    Cd=[card(off,i)for i in range(4)]
    for a,pr in enumerate(L):
        v=[I(mul(pr,P))/lam[i+(i==3)]for i,P in enumerate(Cd)]
        v=v[:3]+[Z,v[3]]
        V.append(v)
        U.append([w-val(pr,c)for w,c in zip(v,raw,strict=True)])
        zero(U[-1][3])
        for j in range(4):zero(dot(lam,[c**j*w for c,w in zip(raw,U[-1],strict=True)])-
                               sum(b*c**j*v[a]for b,c,v in zip(wb,old,mu,strict=True)))
    T=[O-c for c in raw]
    piv=[[lam[i]*v[i]for i in range(2)]for v in V[:2]]
    den=nz(det(*piv))
    v=[Z,Z,T[2]**2/(2*nz(T[3]))]
    v[:2]=solve2(*piv,[-lam[2]*v[2]*w[2]for w in V[:2]])
    M=[[Z]*5 for _ in range(5)]
    for i in range(3):M[3][i]=v[i]
    M[2][1]=(T[1]**2/2-T[3]*v[1])/nz(T[2])
    h=T[3]**2-2*T[3]*T[2]/3
    r=[T[0]**2/2-T[3]*v[0],T[0]**3/3+(h-T[3]**2)*v[0]]
    M[1][0],M[2][0]=solve2([T[1],T[2]],[T[1]**2,T[2]**2],r)
    for i in range(4):M[4][i]=T[i]-sum(M[j][i]for j in range(4))
    B=[[u*lam[i]/lam[j]for i,u in enumerate(v0)]for j,v0 in enumerate(M)]
    d=[Z]*3+[-lam[3]*T[3]**2/2,Z]
    d2=[sum(lam[j]*T[j]**2*B[j][i]for j in range(5))-lam[i]*T[i]**3/3 for i in range(5)]
    bd=[d[3]*B[3][i]for i in range(5)]
    for i in range(5):
        zero(sum(lam[j]*B[j][i]for j in range(5))-lam[i]*T[i])
        zero(sum(lam[j]*T[j]*B[j][i]for j in range(5))-lam[i]*T[i]**2/2-d[i])
    for f in V[:2]:
        zero(dot(d,f));zero(dot(bd,f));zero(dot(d2,f))
    for i,c in enumerate(raw):
        row=[a-sum(B[i][j]*val(v,raw[j])for j in range(i))
            +sum(U[k][i]*q[k][l]for k in range(5))
            for l,(a,v) in enumerate(zip(integ(D,c),zip(*D,strict=True),strict=True))]
        A.append(row+B[i][:i])
        zero(sum(A[-1])-c)
    b=[Z]*14
    for j,v0 in zip(OLDIDX,wb,strict=True):b[j]=v0
    b+=lam
    assert [len(v)for v in A]==list(range(19))
    assert all(any(0 not in u-v for u,v in zip(A[i],pad(A[j],i),strict=True))
               for i in range(19)for j in range(i))
    if emit:
        print("physical raw noncollision clock from exact quadratic factor",bp.str(17))
        print("actual 12 scalar moments, pure e second deviation, two true cost-three lower tests",den.str(12))
        print("19 distinct strict physical rows, no assumed merge")
    return A,b,(D,q,old,mu,raw,lam,V,U,B)
if __name__=="__main__":build(True)
