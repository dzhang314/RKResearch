#!/usr/bin/env python3
"""Finite anchors and independent exact checks of displayed physical taps."""
from fractions import Fraction as F
from itertools import permutations
from math import isqrt,lcm,prod
try:
    from flint import nmod_poly
except ImportError:
    nmod_poly=None

D=(1,-27,225,-825,1485,-1287,429)
def horner(f,x):
    t=0
    for u in reversed(f):t=t*x+u
    return t

def multiply_linear(f,z):
    g=[0]*(len(f)+1)
    for j,c in enumerate(f):
        g[j]-=c*z
        g[j+1]+=c
    return g

def root_check(p):
    assert all(p%d for d in range(2,isqrt(p)+1))
    S=[r for r in range(p) if not horner(D,r)%p]
    assert len(S)==6 and 0 not in S and 1 not in S and all((1-r)%p in S for r in S)
    half,card=1,1
    for a,b in permutations(S,2):
        d=(2*b-a)%p
        assert d
        half=half*d%p
        f=[0,1]
        for r in S:
            if r!=b:f=multiply_linear(f,r)
        assert len(f)==7 and all(not horner(f,r)%p for r in (0,*[q for q in S if q!=b]))
        den=lcm(*range(1,len(f)+1))
        pf=[0]+[c*(den//(i+1)) for i,c in enumerate(f)]
        va=horner(pf,a)*pow(den,-1,p)%p
        assert va
        if nmod_poly is not None:
            assert int(nmod_poly(pf,p)(a))==va*den%p
        card=card*va%p
    print(f"{p}: 30 ordered half guards product {half}; 30 unequal cardinal primitives product {card}.")

def integrate_moment(a,j):return a**(j+1)/(j+1)
def exact_raw():
    count=0
    S=[F(j,11) for j in range(-4,9) if j]
    for a,x,z in permutations(S,3):
        if min(a,x,z)==0 or x==a/2 or z==a/2:continue
        gx=x*(x-a)*(x-a/2)
        gz=z*(z-a)*(z-a/2)
        assert gx and gz
        delta=x**3*gz/(6*gx)
        T=(z**3/6-delta)/(x*(z-x))
        Dz=(z**3/3-x*z*z/2+delta)/(z*(z-x))
        Sx=a**3*(2*z-a)/(12*x*(x-z)*(x-a))
        Sz=a**3*(2*x-a)/(12*z*(z-x)*(z-a))
        Da=(a**4/4-(x+z)*a**3/3+x*z*a*a/2)/(a*(a-x)*(a-z))
        assert x*T+z*Dz==z*z/2 and x*x*T+z*z*Dz-z**3/3==delta
        assert x**3*T+z**3*Dz-z**4/4==z**3*(z-2*x)/12+(x+z)*delta
        assert Sx and Sz
        assert all(x**j*Sx+z**j*Sz+a**j*Da==integrate_moment(a,j) for j in (1,2,3))
        assert Sx*x**3/6+Sz*delta==0
        # Separately test the signed second-clean quartic identity.
        J=a*x**4/12-x**5/20
        R=x**3*(2*a-x)/(6*(2*x-a))
        assert J+R*(9*a*a/5-(a+x)*(3*a/2)+a*x)==x**3*(a-x)**3/(10*(2*x-a))
        count+=1
    assert count
    print(f"{count} independent exact rational tap/moment checks (universal identities checked in Lean).")

if __name__=="__main__":
    for p in (202751,202987):root_check(p)
    exact_raw()
