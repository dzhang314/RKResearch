"""Five strict old rows, true clock/primitive collinearity and a free rough tap."""
from fractions import Fraction as F
from pathlib import Path
from itertools import permutations
import sys
ROOT=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(ROOT/'erk12-twenty-r5-moving-jacobi-depth-four'))
from verify import I,ev,ip,boxes

def nz(q):return q.sign() if isinstance(q,I) else bool(q)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def co(a,q):return [x*q for x in a]
def plus(a,b):return [v+w for v,w in zip(a,b,strict=True)]
def sub(a,b):return plus(a,co(b,-1))
def act(A,v):return [dot(r,v)for r in A]
def cp(c,d):return [x*y for x,y in zip(c,d,strict=True)]
def power(c,n):return [x**n for x in c]
def solve(A,B):
    n=len(A)
    M=[list(r)+list(q)for r,q in zip(A,B,strict=True)]
    for j in range(n):
        z=next(k for k in range(j,n)if nz(M[k][j]))
        M[j],M[z]=M[z],M[j]
        u=1/M[j][j];M[j]=co(M[j],u)
        for k in range(n):
            if k!=j:M[k]=sub(M[k],co(M[j],M[k][j]))
    return [r[n:]for r in M]
def nodal_eval(xs,vs,z):
    from math import prod
    return sum(v*prod((z-t)/(x-t) for j,t in enumerate(xs)if j!=i)
               for i,(x,v) in enumerate(zip(xs,vs,strict=True)))
def det4(A):
    return sum((-1)**sum(p[i]>p[j]for i in range(4)for j in range(i+1,4))*
               A[0][p[0]]*A[1][p[1]]*A[2][p[2]]*A[3][p[3]]
               for p in permutations(range(4)))
def build(a,b,c,r,u):
    Z=0*a;O=1+Z
    L=[[],[a],[b-u,u]];x=[Z,a,b]
    d=sub(act(L,x),co(power(x,2),F(1,2)))
    e=sub(act(L,power(x,2)),co(power(x,3),F(1,3)))
    f=act(L,d)
    assert nz(d[1]) and nz(d[2]) and nz(f[2])
    E=lambda z:e[1]/d[1]+(z-a)*(e[2]/d[2]-e[1]/d[1])/(b-a)
    H=lambda z:(z-a)*(f[2]/d[2])/(b-a)
    def row(x0,clocks,t):
        ee,hh=E(x0),H(x0)
        ec=[z*z-ee*z for z in clocks[1:]]
        fc=[dd-hh*z for dd,z in zip(d[1:],clocks[1:],strict=True)]
        w,z=x0**3/3-ee*x0*x0/2,-hh*x0*x0/2
        if len(clocks)==4:w,z=w-t*ec[2],z-t*fc[2]
        de=ec[0]*fc[1]-ec[1]*fc[0]
        assert nz(de)
        v1=(w*fc[1]-ec[1]*z)/de
        v2=(ec[0]*z-w*fc[0])/de
        return [x0-v1-v2,v1,v2]if len(clocks)==3 else [x0-t-v1-v2,v1,v2,t]
    L.append(row(c,x,Z))
    d.append(dot(L[-1],x)-c*c/2);x.append(c)
    assert nz(d[-1])
    p0=row(r,x,Z)
    # Derivative of the actual row with respect to its final physical coefficient.
    p1=sub(row(r,x,O),p0)
    y=x+[r]
    u1=cp(x,d)
    g=nodal_eval(x[1:],[v/z for v,z in zip(act(L,u1)[1:],d[1:],strict=True)],r)
    k0=dot(p0,u1)-g*(dot(p0,x)-r*r/2)
    kw=dot(p1,u1)-g*dot(p1,x)
    assert nz(kw)
    # The actual 4x4 determinant has this same affine equation.
    vd=(b-a)*(c-a)*(r-a)*(c-b)*(r-b)*(r-c)
    det_slope=d[1]*d[2]*d[3]*vd*kw
    assert nz(det_slope)
    u5=-k0/kw
    A=L+[plus(p0,co(p1,u5))]
    d0=d+[dot(A[-1],x)-r*r/2]
    assert nz(d0[-1])
    f0=cp(y,d0)
    f1=cp(y,f0)
    f2=act(A,f0)
    K=det4(list(zip(d0,f0,f1,f2,strict=True))[1:])
    M=[list(k)for k in zip(power(y,0),y,power(y,2),d0,f0,strict=True)]
    D=solve(M,[[O if i==j else Z for j in range(5)]for i in range(5)])[:3]
    def read(vec):return act(D,vec)
    sx=sub([Z,Z,Z,O],read(power(y,3))+[Z])
    J=read(f2)
    K5=read(cp(y,f2))
    assert nz(J[2])
    # Quotient read of actual C L(Cd), invariant under rescaling Cd.
    mu=(J[2]*K5[1]-J[1]*K5[2])/(J[2]*J[2])
    c3=act(A,power(y,3))
    p4=sub([Z,Z,Z,Z,O/4],read(c3)+[Z,Z])
    return dict(A=A,D=D,y=y,gate=K,slope=kw,tap=u5,sigma=sx,J=J,
                Cquad=read(f1),P5=K5,mu=mu,primitive=p4,d=d0,
                det_slope=det_slope,sigma5=sub([Z,Z,Z,Z,Z,O],read(power(y,5))+[Z,Z,Z]))

def verify():
    a,b,c,r=F(1,5),F(2,5),F(3,5),F(4,5)
    p=build(a,b,c,r,F(1,4))
    Z=F(0);y=p['y'];D=p['D'];A=p['A']
    assert p['gate']==0
    assert all(sum(row)==x and len(row)==i for i,(row,x) in enumerate(zip(A,y,strict=True)))
    # Enumerate actual binary words, check the exact true projections, and compare
    # the determinant by changing only the genuine last physical tap.
    rq=[p['d'],cp(y,p['d'])]
    v=[([F(1)]*5,[F(1)])]
    c3=power(y,3)
    for i in range(1,4):
        v=[w for x,h in v for w in ((act(A,x),ip(h)),(cp(y,x),[Z]+h))]
        for w,f in v:
            if i<=2:
                assert list(f)+[Z]*(3-len(f))==act(D,w)
                continue
            m=f[-1]
            z=sub(w,co(c3,m))
            assert act(D,z)==[Z]*3
            assert sub(f,act(D,w)+[Z])==co(p['sigma'],m)
            diff=sub([Z]+f,act(D,cp(y,w))+[Z,Z])
            ref=sub(diff,co(sub([Z]+[Z,Z,Z,F(1)],act(D,power(y,4))+[Z,Z]),m))
            f2=sub(ip(f),act(D,act(A,w))+[Z,Z])
            refA=sub(f2,co(p['primitive'],m))
            assert ref[3:]==refA[3:]==[Z,Z]
            J=p['J'];assert ref[:3]==co(J,ref[2]/J[2])
            assert refA[:3]==co(J,refA[2]/J[2])
    assert p['Cquad']==co(p['J'],p['Cquad'][2]/p['J'][2])
    actual=det4(list(zip(rq[0],rq[1],cp(y,rq[1]),act(A,rq[1]),strict=True))[1:])
    assert actual==0 and p['det_slope']
    print('literal rational old bank: all original lower words and separate/paired quartic span')
    print('actual determinant slope',p['det_slope'],'and normalized slope',p['slope'])
    print('rational emitted row5 actual last tap',p['tap'],'sigma',p['sigma'],'J',p['J'],'depth5 mu',p['mu'])
    Q,Y,w=boxes()
    a,b,c,r=[Y[i]for i in (2,3,5,7)]
    g=build(a,b,c,r,I(F(1,4)))
    h=build(a,b,c,r,I((F(1,4)+F(1,10**10))))
    box=build(a,b,c,r,I(F(1,4),(F(1,4)+F(1,10**10))))
    gap=g['mu']-h['mu']
    assert -F(4846,10**12)<gap.l<gap.u<-F(4703,10**12)
    assert F(785237,10**7)<box['slope'].l<box['slope'].u<F(785262,10**7)
    assert box['mu'].sign() and box['det_slope'].sign()
    assert any((v-w).sign()for v,w in zip(g['sigma'],h['sigma'],strict=True))
    print('strict real mesh guard on actual row5 coefficient throughout u∈[.25,.2500000001]:',box['slope'])
    print('true normalized (C L Cd) change, with the same quartic rank:',gap)
    print('PASS: actual independent old degree and genuinely varying depth-five quotient')
if __name__=='__main__':verify()
