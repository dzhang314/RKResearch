#!/usr/bin/env python3
"""Exact coefficient-field determinant guards at the two exceptional fifths."""
from fractions import Fraction as F
from math import gcd, isqrt, lcm, prod
try:
    from flint import nmod_poly
except ImportError:
    nmod_poly=None
D=[1,-27,225,-825,1485,-1287,429]
CASES=(
 ("dormant fifth",[-F(4,35),F(6,7),-F(12,7),1],[-3,12,-10]),
 ("sigma=-1",[-F(1,14),F(9,14),-F(3,2),1],[6,-30,30]),
)
PRIMES=(1237,1361,202751,202987)
def hor(f,x):
    r=0
    for a in reversed(f):r=r*x+a
    return r
def trim(f):
    while f and not f[-1]:f.pop()
    return f
def rem(f,q):
    f=list(map(F,f));q=list(map(F,q))
    for j in range(len(f)-len(q),-1,-1):
        g=f[j+len(q)-1]/q[-1]
        for k,a in enumerate(q):f[j+k]-=g*a
    assert not any(f[len(q)-1:])
    return trim(f[:len(q)-1])
def gcd_q(f,g):
    while g:f,g=g,rem(f,g)
    x=F(f[-1])
    return [F(x0)/x for x0 in f]
def pad(v):
    return v+[0]*(3-len(v))
def det(M):
    (a,b,c),(d,e,f),(g,h,i)=M
    return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
def exact_bar(q,f):
    # Each coefficient of g(a z)=D(a z)/(a(z-1))
    # is sum_{k>j} D_k a^{k-1}, using the literal D(a)=0.
    cc=[]
    for i in range(1,7):
        v=pad(rem([D[i]]*i,q))
        cc.append(det([v,f,pad(rem([0]+f,q))]))
    den=lcm(*(F(c).denominator for c in cc))
    n=[int(den*c) for c in cc]
    assert gcd_q(D,n)==[1]
    return cc,den,n
def loc(r,p):
    return F(r).numerator*pow(F(r).denominator,-1,p)%p
def check():
    data=[]
    expected=[(35,[5670,-78750,375375,-800415,783783,-287001]),
              (49,[68040,-850500,3742200,-7484400,6949800,-2432430])]
    assert 35*hor(CASES[0][1],2)==96
    for (tag,q,f),(want_den,want_num) in zip(CASES,expected):
        cc,den,n=exact_bar(q,f)
        assert (den,n)==(want_den,want_num)
        print(tag,"integer numerator",n,"denominator",den,"rational gcd [1]")
        data.append((cc,den,n))
    for p in PRIMES:
        assert p>7 and 429%p and all(p%j for j in range(2,isqrt(p)+1))
        roots=[r for r in range(p) if hor(D,r)%p==0]
        assert len(roots)==6 and 0 not in roots and 1 not in roots
        products=[]
        for j,((tag,q,f),(cc,den,n)) in enumerate(zip(CASES,data)):
            rr=[]
            for a in roots:
                v=hor(n,a)*pow(den,-1,p)%p
                assert v
                if nmod_poly is not None:
                    mk=lambda x:nmod_poly([loc(c,p) for c in x],p)
                    x=mk([0,1]);dd,dr=divmod(mk(D),x-a)
                    assert dr.is_zero()
                    Q,F0=mk(q),mk(f)
                    row=(dd.compose(x*a)%Q,F0,(x*F0)%Q)
                    M=[[int(z[i]) for i in range(3)] for z in row]
                    assert det(M)%p==v
                rr.append(v)
            products.append(prod(rr)%p)
        assert products=={1237:[336,377],1361:[1327,1220],202751:[175620,149643],
                          202987:[147063,8297]}[p]
        print(p,"fixed determinant products",products)
    return data
if __name__=="__main__":
    check()
