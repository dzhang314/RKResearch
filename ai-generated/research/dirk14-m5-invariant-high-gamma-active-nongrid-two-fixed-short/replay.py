#!/usr/bin/env python3
"""Exact short late-contrast guards for a second fixed root and an active non-G pole."""
from sparse_int import P as Poly,var,sylvester
from itertools import combinations
from math import isqrt
from pathlib import Path
from hashlib import sha256
from sys import argv
try:
    from flint import fmpz_mpoly_ctx,nmod_poly
except ImportError:
    fmpz_mpoly_ctx=nmod_poly=None
D=[1,-27,225,-825,1485,-1287,429]
PRIMES=(1237,1361,202751,202987)
s,t,a,_=map(var,range(4)) # s is sigma; in the repeat formulas this variable is u.
Z=Poly(0); U=Poly(1)
J=list(map(Poly,D))
def div_linear(f,r):
    n=[f[-1]]
    for c in reversed(f[1:-1]):n.append(c+r*n[-1])
    return n[::-1]
g=div_linear(J,a)
d=(s-7)*(s-6)*(s-5)
E=-s*(s-7)*(s-2)*(s-1)
q=[24*t**3,36*(s-5)*t*t,12*(s-6)*(s-5)*t,d]
F=[6*t*t,6*(s-4)*t,(s-4)*(s-5)]
Ss=((U,),(Z,U),(-a,U))
def ev(f,x):
    v=x*0
    for c in reversed(f):v=v*x+c
    return v
def conv(f,g):
    v=[Z]*(len(f)+len(g)-1)
    for i,x in enumerate(f):
        for j,y in enumerate(g):v[i+j]+=x*y
    return v
def rembar(f,q):
    f=f[:]
    n=max(0,len(f)-len(q)+1);d0=q[-1]
    for j in range(n-1,-1,-1):
        c=f[j+len(q)-1]
        f=[v*d0 for v in f]
        for i,b in enumerate(q):f[j+i]-=c*b
    assert not any(f[len(q)-1:])
    return f[:len(q)-1],n

def setup():
    # Exact g(a z), Q=A3+u B2, and C; all input fractions cleared.
    gg=[p*a**j for j,p in enumerate(g)]
    Qbar=[-5+14*s,45-70*s,-105+70*s,Poly(70)]
    V=conv(Qbar,[Poly(-1),U])
    C=[sum(V[k]*(60//(k-j+1)) for k in range(j+1,5)) for j in range(4)]
    R,_=rembar(conv(gg,C),Qbar)
    assert R[0].deg(0)==1
    Q3=list(map(Poly,[-4,30,-60,35]))
    F3=list(map(Poly,[-3,12,-10]))
    M=[rembar(x,Q3)[0] for x in (gg,F3,[Z]+F3)]
    return Qbar,R,M

def rows(p):
    from math import prod
    D0=setup()
    Qbar,R,M=D0
    assert p>7 and 429%p and all(p%j for j in range(2,isqrt(p)+1))
    rs=[j for j in range(p) if ev(D,j)%p==0]
    assert len(rs)==6 and 0 not in rs and 1 not in rs
    allrows=[]
    for a in rs:
        r=[f.specialize(a,0,p) for f in R]
        c=r[0][1];assert c
        u=-r[0][0]*pow(c,-1,p)%p
        c2=ev(r[2],u)%p;assert c2
        eta=-ev(r[1],u)*pow(c2,-1,p)%p
        qroot=ev([ev(q.specialize(a,0,p),u)%p for q in Qbar],2*eta)%p
        m=[[f.specialize(a,0,p)[0] for f in rt] for rt in M]
        det=(m[0][0]*(m[1][1]*m[2][2]-m[1][2]*m[2][1])
             -m[0][1]*(m[1][0]*m[2][2]-m[1][2]*m[2][0])
             +m[0][2]*(m[1][0]*m[2][1]-m[1][1]*m[2][0]))%p
        assert qroot and det
        if nmod_poly is not None:
            Fp=lambda v:nmod_poly(v,p)
            x=Fp([0,1]); dd,rem=divmod(Fp(D),x-a)
            assert rem.is_zero()
            gg=dd.compose(x*a)
            inv=lambda q:pow(q,-1,p)
            U=Fp([0,1]);one=Fp([1]);z=Fp([])
            A=[-one*inv(14),9*one*inv(14),-3*one*inv(2),one]
            B=[one*inv(5),-one,one,z]
            QQ=[x+U*y for x,y in zip(A,B)]
            VV=[-QQ[0]]+[QQ[j-1]-QQ[j] for j in range(1,4)]+[one]
            C=[sum(VV[k]*inv(k-j+1) for k in range(j+1,5)) for j in range(4)]
            fg=[z]*(gg.degree()+1+len(C)-1)
            for i,b in enumerate(gg.coeffs()):
                for j,c0 in enumerate(C):fg[i+j]+=int(b)*c0
            for j in range(len(fg)-4,-1,-1):
                w=fg[j+3]
                for k,q in enumerate(QQ):fg[j+k]-=w*q
            root=-fg[0][0]/fg[0][1]
            assert int(root)==u and int(-fg[1](u)/fg[2](u))==eta
            assert 70*sum(int(v(u))*pow(2*eta,j,p) for j,v in enumerate(QQ))%p==qroot
            dq=Fp([-4*inv(35),6*inv(7),-12*inv(7),1])
            ff=Fp([-3,12,-10])
            uu=[gg%dq,ff,(x*ff)%dq]
            v=[int(z[i]) for z in uu for i in range(3)]
            bare=(v[0]*(v[4]*v[8]-v[5]*v[7])-v[1]*(v[3]*v[8]-v[5]*v[6])+v[2]*(v[3]*v[7]-v[4]*v[6]))%p
            assert bare*35**4%p==det
        allrows.append([c,c2,qroot,det])
    return allrows
if __name__=='__main__':
    from math import prod
    for p in PRIMES:
        dat=rows(p)
        counts=[prod(row)%p for row in zip(*dat)]
        if '--emit-lean' in argv:
            if p==1237:print("def exact1237 : List (List Int) := "+repr(dat))
        else:
            if p==1237:
                assert ("def exact1237 : List (List Int) := "+repr(dat)) in Path(__file__).with_name(
                    "M5InvariantNongridTwoFixedShort.lean").read_text().splitlines()
            print(p,"six short fixed roots; pivot/ratio/primitive/dormant products",counts)
