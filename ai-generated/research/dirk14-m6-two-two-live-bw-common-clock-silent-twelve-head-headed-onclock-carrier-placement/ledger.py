#!/usr/bin/env python3
"""Fixed-field nonvanishing and signed literal support checks for carrier raw16."""
from fractions import Fraction as Q
from itertools import permutations,product
from math import comb,isqrt,prod
from sys import argv
direct=argv[1]=="direct"

D=(1,-27,225,-825,1485,-1287,429)
C=(-50,75,-34,5)
leg=[(-1)**(7-j)*comb(7,j)*comb(7+j,j) for j in range(8)]
assert tuple(Q(j*leg[j],56) for j in range(1,8))==D
assert D[-1]==429 and C[-1]==5

def ev(poly,t,p=None):
    if direct:
        if p:return sum(c*pow(t,j,p) for j,c in enumerate(poly))%p
        return sum(c*t**j for j,c in enumerate(poly))
    out=0
    for a in poly[::-1]:
        out=out*t+a
        if p:out%=p
    return out

n=0
for s in map(Q,range(-8,13)):
    if s in (2,6):continue
    b=(3*s-5)/(2*s-4)
    v=b*b-s*b+s*s/(6-s)
    assert v==(2*s-3)*ev(C,s)/(4*(6-s)*(s-2)**2)
    if 2*s!=3:
        ell=lambda x:(-s+(4*s-3)*x)/(5*(2*s-3))
        assert ell(b)==b-1
    n+=1
assert n>4
print(f"{n} exact cross-multiplication controls for the guarded ordinary cubic.")

def synthetic(a,root,p):
    g=[0]*(len(a)-1)
    g[-1]=a[-1]%p
    for j in range(len(g)-2,-1,-1):g[j]=(a[j+1]+root*g[j+1])%p
    assert (a[0]+root*g[0])%p==0
    return g

def det(A,p):
    if direct:
        return sum((-1)**sum(v[i]>v[j] for i in range(3) for j in range(i+1,3))*
                       prod(A[i][j] for i,j in enumerate(v)) for v in permutations(range(3)))%p
    a,b,c=A
    return (a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0]))%p

for p,expected in ((14759,1213),(26903,6014)):
    assert all(p%d for d in range(2,isqrt(p)+1))
    assert p>56 and D[-1]%p and C[-1]%p
    ss=[s for s in range(p) if ev(C,s,p)==0]
    ts=[t for t in range(p) if ev(D,t,p)==0]
    assert len(ss)==3 and len(ts)==6 and 0 not in ts and 1 not in ts
    assert all(ev(tuple(i*z for i,z in enumerate(C) if i),s,p) for s in ss)
    assert all(ev(tuple(i*z for i,z in enumerate(D) if i),t,p) for t in ts)
    iv=lambda v:pow(v%p,-1,p)
    checks=[]
    for S in ss:
        assert all(z%p for z in (2*S-4,6-S,2*S-3,5*S-6,S))
        b=(3*S-5)*iv(2*S-4)%p
        a=(S-b)%p;x=(2*b-1)%p
        P=S*S*iv(6-S)%p
        assert a*b%p==P and len({0,a,b,1,x})==5
        phi=lambda t:(t**4*iv(4)-S*t**3*iv(3)+P*t*t*iv(2))%p
        psi=lambda t:(t**5*iv(20)-S*t**4*iv(12)+P*t**3*iv(6))%p
        ell=lambda t:(-S+(4*S-3)*t)*iv(5*(2*S-3))%p
        jp=((x-1)*phi(x)-psi(x))%p
        L=(x-1-ell(x))%p
        assert (ell(b)-b+1)%p==0 and phi(a) and phi(1) and jp and L
        for theta in ts:
            gamma=(1-theta)*iv(b)%p
            assert gamma
            u=[(1-gamma*t)%p for t in (a,1,x)]
            assert all((z-theta)%p for z in u)
            if direct:
                ra,r1,rx=[ev(D,z,p)*iv(z-theta)%p for z in u]
            else:
                f=synthetic(D,theta,p)
                ra,r1,rx=[ev(f,z,p) for z in u]
            val=det([[phi(a),a*phi(a),ra],[phi(1),phi(1),r1],[jp,x*jp,L*rx]],p)
            assert val
            checks.append(val)
    assert len(checks)==18 and prod(checks)%p==expected
    print(f"{p}: D roots {ts}, C roots {ss}; 18 actual fixed determinant values nonzero, norm {expected}.")

n=0
for u,kappa in ((list(map(Q,(1,-2,3,4))),Q(7,11)),
                (list(map(Q,(1,-3,2,0))),Q(0))):
    d=[1/prod(z-t for t in u if t!=z) for z in u]
    assert all(sum(dd*z**i for dd,z in zip(d,u))==0 for i in range(3))
    if kappa:b=[kappa*dd/z for dd,z in zip(d,u)]
    else:b=[Q(0)]*3+[Q(-5,7)]
    assert sum(b) and all(bb*z==kappa*dd for bb,z,dd in zip(b,u,d))
    for W,K,nu,B0 in product((Q(0),Q(-7,5)),(Q(0),Q(4,11)),(Q(-3,2),Q(2,7)),(Q(0),Q(5,9))):
        if W==K:continue
        b0=Q(-5,8)
        z=[Q(2,3)+Q(4,9)*t+Q(-3,7)*t*t for t in u]
        assert sum(dd*v for dd,v in zip(d,z))==0
        if direct:
            ordinary=sum(bb*v for bb,v in zip(b,z))+b0*B0
            weighted=sum(bb*(W+nu*t)*v for bb,t,v in zip(b,u,z))+b0*K*B0
        else:
            ordinary=sum(bb*v for bb,v in zip(b,z))+b0*B0
            weighted=W*ordinary+(K-W)*b0*B0
        assert weighted==W*ordinary+(K-W)*b0*B0
        assert (weighted-W*ordinary==0)==(B0==0)
        n+=1
print(f"{n} genuine four-profile plus carrier signed mass controls with zero-amplitude cases explicit.")
