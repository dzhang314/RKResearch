"""Literal two active quadratic-defect anchors and exact seven-row old census."""
from sympy import QQ, sqrt
from functools import cache
from itertools import combinations_with_replacement,product
from sympy.polys.matrices import DomainMatrix
from sympy.polys.fields import field
from sympy.polys.rings import ring
from math import prod

def fixture(F,r):
    O,Z=F.one,F.zero
    P,t=ring("t",F)
    def ev(p,x):
        return sum((v*(x**j if j else O)for (j,),v in p.items()),Z)
    def J(p,x):
        return sum((v*x**(j+1)/(j+1)for (j,),v in p.items()),Z)
    def cards(x):
        return [prod((t-b)/(a-b)for b in x if a!=b)for a in x]
    def dot(a,b):
        return sum((x*y for x,y in zip(a,b)),Z)
    def ip(xs,vals):
        return sum((c*prod((t-b)/(a-b)for b in xs if a!=b)for a,c in zip(xs,vals)),P.zero)
    assert r*r-3*r+1==Z
    z=r+1
    X=[Z,O,r,z]
    hh=[Z,O/6,-r/6,5*(r-1)/6]
    B=3*O/2
    A=[[Z],[O/2,O/2]]
    A.append([J(p,r)+hh[2]*p.get((2,),Z)for p in cards([Z,O,r])])
    def cp(j):
        return [x**j if j else O for x in X]
    def d(i,j):
        return dot(A[i],cp(j))-X[i]**(j+1)/(j+1)
    T4=ip([O,r],[d(i,4)/hh[i]for i in (1,2)])
    R0=ip([O,r],[dot(A[i],hh)/hh[i]for i in (1,2)])
    cz=cards(X)
    az=[J(p,z)for p in cz]
    bz=[p.get((2,),Z)+B*p.get((3,),Z)for p in cz]
    C=t*(t-1)*(t-r)*(t-z)
    assert J(C,z)==Z
    assert C.get((2,),Z)+B*C.get((3,),Z)+ev(T4,z)==Z
    u2=bz[3]
    u1=az[3]+bz[1]*hh[1]+bz[2]*hh[2]-ev(R0,z)
    u0=az[1]*hh[1]+az[2]*hh[2]
    assert u2-3*O/10+r/5==Z and u2!=Z
    assert u1-(r+1)/6==Z and u0-5*O/36+5*r/24==Z
    assert u1*u1-4*u2*u0==Z and u2*hh[3]**2+u1*hh[3]+u0==Z
    A.append([a+b*hh[3]for a,b in zip(az,bz)])
    T5=ip(X[1:4],[d(i,5)/hh[i]for i in (1,2,3)])
    R1=ip(X[1:4],[dot(A[i],[x*h for x,h in zip(X,hh)])/hh[i]for i in (1,2,3)])
    b0,b1,br,bz=[J(p,z)for p in cards(X)]
    assert (1-z)*hh[1]*b1+(r-z)*hh[2]*br==Z
    g=-(b1*hh[1]+br*hh[2])/hh[3]
    A.append([b0,b1,br,g,bz-g])
    X=X+[z]; hh=hh+[Z]
    for i,(x,h) in enumerate(zip(X,hh)):
        assert d(i,0)==d(i,1)==Z and d(i,2)-h==Z and d(i,3)-B*h==Z
        assert d(i,4)-h*ev(T4,x)==Z and d(i,5)-h*ev(T5,x)==Z
        assert dot(A[i],hh)-h*ev(R0,x)==Z
        assert dot(A[i],[v*j for v,j in zip(X,hh)])-h*ev(R1,x)==Z
    return locals()


def lift(K,r):
    m=fixture(K,r)
    X=[K.zero,-K.one,2*K.one]+m["X"][1:]
    f=[K.zero]*3+[-v/3 for v in m["hh"][1:]]
    O,Z=K.one,K.zero
    A=[[Z],[-5*O/6,-O/6],[14*O/3,-8*O/3,Z]]
    for row,v in zip(m["A"][1:],f[3:]):
        A.append([row[0]-3*v/2,v,v/2]+row[1:])
    dot=lambda p,q:sum((u*v for u,v in zip(p,q)),Z)
    ap=lambda u:[dot(p,u)for p in A]
    power=lambda j:[u**j if j else O for u in X]
    assert ap(power(0))==X
    g=[v-u*u/2 for v,u in zip(ap(X),X)]
    h=[v-u**3/3 for v,u in zip(ap(power(2)),X)]
    assert g==[Z,-O/3,2*O/3]+[Z]*4
    assert h==[Z,O/6,-16*O/3]+[Z]*4
    cg=[u*v for u,v in zip(X,g)]
    assert all(q+d*(x/2+O/3)==v for q,d,x,v in zip(ap(cg),g,X,f))
    assert all(v==Z for v in ap(g)[3:])
    assert all(A[i][1]!=Z and A[i][2]!=Z for i in (3,4,5))
    assert X[5]==X[6] and f[5]!=Z and f[6]==Z
    @cache
    def parts(n,k=1):
        return [()] if not n else [(j,*p)for j in range(k,n+1)for p in parts(n-j,j)]
    levels,reads,fac=[[]],[],[]
    F=[[]for _ in range(8)]
    for n in range(1,8):
        levels.append([])
        for pat in parts(n-1):
            for forest in product(*[combinations_with_replacement(levels[k],pat.count(k))for k in sorted(set(pat))]):
                cs=[i for v in forest for i in v]
                a=n*prod(fac[i]for i in cs)
                w=[prod((reads[j][i]for j in cs),start=O)for i in range(7)]
                err=[u-O*n/a*v for u,v in zip(w,power(n-1))]
                assert err[0]==err[6]==Z
                for i in range(n,8):F[i].append(err)
                levels[n].append(len(fac)); fac.append(a); reads.append(ap(w))
    rank=lambda arr:DomainMatrix(arr,(len(arr),len(arr[0])),K).rank()
    modes=[g,cg]+[[v*x for v,x in zip(f,power(j))]for j in range(3)]
    for n in range(3,8):
        assert rank(F[n])==rank(F[n]+modes[:n-2])==n-2
    assert len(fac)==85 and rank([power(j)for j in range(8)]+modes[:4])==7

K=QQ.algebraic_field(sqrt(5))
for sig in (1,-1):
    kr=K.from_sympy((3+sig*sqrt(5))/2)
    F,y=field("y",K); r=F(kr)
    z=r+1
    m=fixture(F,r)
    O,Z=F.one,F.zero
    A,X,H,T4,T5,R0,R1,J,ev,ca,P,t,B=[m[k]for k in ("A","X","hh","T4","T5","R0","R1","J","ev","cards","P","t","B")]
    lift(K,kr)
    print("Embedding %+d: both distinct physical anchors active, first proper quiet true, all 85 original profiles and ranks 1/2/3/4/5."%sig)
    L,v=ring("v",F)
    def K4(p):return p.get((2,),Z)+B*p.get((3,),Z)+ev(T4,y)*p.get((4,),Z)
    cc=prod(t-i for i in (Z,O,r,z,y))
    f0=J(cc,y)+v*(K4(cc)+ev(T5,y))
    W=[J(p,y)+v*K4(p) for p in ca([Z,O,r,z,y])]
    a0,a1,ar,az,ay=W
    f1=(1-z)*a1*H[1]+(r-z)*ar*H[2]+(y-z)*ay*v-v*(ev(R1,y)-z*ev(R0,y))
    ll,nn=f0.get((1,),Z),f0.get((0,),Z)
    a,b,c=[f1.get((j,),Z)for j in (2,1,0)]
    res=a*nn*nn-b*nn*ll+c*ll*ll

    S=F(K.from_sympy(sig*sqrt(5)))
    assert res+(2+S)/60*y**3*(y-1)*(y-r)*(y-z)**5==Z
    C=t*(t-1)*(t-r)*(t-z)
    p0=C.get((2,),Z)+B*C.get((3,),Z)+ev(T4,Z)
    assert p0-(9*O/2+21*S/10)==Z and p0!=Z
    assert J(C,O)+11*O/20+S/4==Z and J(C,O)!=Z
    assert J(C,r)-11*O/20-S/4==Z and J(C,r)!=Z
    print("Embedding %+d: exact separated eighth and same-numeric primitive guards leave no independent eighth in this fixture."%sig)
