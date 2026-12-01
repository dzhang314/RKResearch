#!/usr/bin/env python3
"""Exact literal opening and actual return contacts, checked two ways."""
from fractions import Fraction as Q
from itertools import product
from sys import argv
assert len(argv)==2 and argv[1] in ("fast","direct")
direct=argv[1]=="direct"

def solve(a,b):
    a=[list(map(Q,row))+[Q(y)] for row,y in zip(a,b)]
    n=len(a)
    for j in range(n):
        i=next(i for i in range(j,n) if a[i][j])
        a[j],a[i]=a[i],a[j]
        den=a[j][j]
        a[j]=[x/den for x in a[j]]
        for i in range(n):
            if i==j: continue
            u=a[i][j]
            a[i]=[x-u*y for x,y in zip(a[i],a[j])]
    return [r[-1] for r in a]

base=return_count=resonances=0
for s,t,z in product(map(Q,(-4,-2,-1,1,2,3,4)),repeat=3):
    x=2*t
    if s==t or z in (x,t):
        continue
    h=s**3/6
    a,d=solve([[s,t],[s*s,t*t]],[t*t/2,t**3/3]) if direct else (
        t**3/(6*s*(t-s)), t*(2*t-3*s)/(6*(t-s)))
    assert a==t**3/(6*s*(t-s)) and d==t*(2*t-3*s)/(6*(t-s))
    u=h*a
    d3=(2*s-t)*t**3/12
    c4=a*s**4+d*t**4-t**5/5
    assert c4==t**3*(2*t*t/15-(s*s+s*t)/6)
    w3=[z**3*(2*r-z)/(12*k*(k-r)*(k-z))
        for k,r in ((t,x),(x,t))]
    if direct:
        V=solve([[r**j for r in (t,x,z)] for j in (1,2,3)],
                [z**(j+1)/(j+1) for j in (1,2,3)])
    else:
        V=w3+[(z*z/2-w3[0]*t-w3[1]*x)/z]
    assert V[0]==z**3*(4*t-z)/(12*t*t*(z-t))
    assert V[1]==z**3/(24*t*t)
    assert sum(w*r**4 for w,r in zip(V,(t,x,z)))-z**5/5==z**3*(3*z*z-15*t*z+20*t*t)/60
    assert 3*z*z-15*t*z+20*t*t>0
    # Failure of just-one new genuine unmasked value including s=x.
    assert d3+(x-s)*t**3/6==t**4/4
    base+=1
    resonances+=s==x or t==2*s
    for k in (Q(-1),Q(1,3),Q(2)):
        ad=(1-k)*a
        # Solve for the two actual exterior raw taps by the paid first
        # and second shifted scalar moments, or from the closed formulas.
        P=-t**3*k/6
        if direct:
            ud,vd=solve([[x*(x-t),z*(z-t)],
                         [x*x*(x-t),z*z*(z-t)]],[P,t*P/2])
        else:
            vd=t**4*k/(4*z*(z-t)*(z-x))
            ud=(P-vd*z*(z-t))/(x*(x-t))
        assert vd==t**4*k/(4*z*(z-t)*(z-x)) and vd
        td=(t*t/2-ad*s-ud*x-vd*z)/t
        assert ad*s*s+td*t*t+ud*x*x+vd*z*z==t**3/3
        assert (ad*s**3+td*t**3+ud*x**3+vd*z**3)-(a*s**3+d*t**3)==d3*k
        v6=ad*s**4+td*t**4+ud*x**4+vd*z**4-t**5/5
        assert v6==c4+k*(t**4*(15*z-7*t)/60-c4)
        return_count+=1
print("Exact signed opening controls and covered resonant placements",base,resonances)
print("Distinct second-head and original row6 return identities",return_count)
