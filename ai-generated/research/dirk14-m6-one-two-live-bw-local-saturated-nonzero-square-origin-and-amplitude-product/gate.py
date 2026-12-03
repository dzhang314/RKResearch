#!/usr/bin/env python3
"""Small fixed identities for the actual nonzero-square reduction, exact in Q."""
from fractions import Fraction as Q
from itertools import combinations
from math import comb, factorial, prod
import sys

assert sys.argv[1:] in ([], ["direct"])
direct = bool(sys.argv[1:])

def add(a,b):
    out=[Q(0)]*max(len(a),len(b))
    for j,v in enumerate(a): out[j]+=v
    for j,v in enumerate(b): out[j]+=v
    return out

def mul(a,b):
    out=[Q(0)]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b): out[i+j]+=u*v
    return out

def smul(s,a): return [s*v for v in a]
def dx(a): return [i*a[i] for i in range(1,len(a))]
def inte(a): return sum((Q(v,i+1) for i,v in enumerate(a)),Q(0))
def horner(a,x):
    z=Q(0)
    for v in reversed(a): z=z*x+v
    return z
def ev(a,x): return sum((v*x**j for j,v in enumerate(a)),Q(0))

def shifted(n):
    if not direct:
        return [Q((-1)**(n-j)*comb(n,j)*comb(n+j,j)) for j in range(n+1)]
    out=[Q(1)]
    for _ in range(n): out=mul(out,[0,-1,1])
    for _ in range(n): out=dx(out)
    return smul(Q(1,factorial(n)),out)

lo,hi=shifted(6),shifted(7)
d=smul(Q(1,56),dx(hi))
L=add(hi,smul(-1,lo))
D=mul([1,-1],d)
if not direct:
    assert mul([0,1,-1],dx(hi))==smul(Q(7,2),add(lo,mul([1,-2],hi)))
    assert add(add(mul([0,1,-1],dx(dx(hi))),mul([1,-2],dx(hi))),smul(56,hi)) == [0]*8
    assert [horner(hi,Q(x)) for x in (0,1)]==[-1,1]
    assert horner(d,Q(0))==1 and horner(D,Q(1))==0 and horner(L,Q(1))==0
    assert inte(D)==Q(1,56) and inte(L)==0
    assert all(inte([0]*(j+1)+p)==0 for p in (D,L) for j in range(5))
else:
    # Pointwise verification bounds polynomial degrees; the integral is
    # checked separately by exact monomial quadrature against the interpolant.
    for k in range(9):
        x=Q(k,8)
        assert x*(1-x)*ev(dx(hi),x)==Q(7,2)*(ev(lo,x)-(2*x-1)*ev(hi,x))
        assert x*(1-x)*ev(dx(dx(hi)),x)+(1-2*x)*ev(dx(hi),x)+56*ev(hi,x)==0
    assert ev(hi,Q(0))==-1 and ev(hi,Q(1))==1
    assert ev(d,Q(0))==1 and ev(D,Q(1))==ev(L,Q(1))==0
    nodes=[Q(j,12) for j in range(13)]
    weights=[]
    for x in nodes:
        a=[Q(1)]
        for y in nodes:
            if x!=y: a=mul(a,[-y/(x-y),1/(x-y)])
        weights.append(inte(a))
    assert all(sum(w*t**j for w,t in zip(weights,nodes))==Q(1,j+1) for j in range(13))
    assert sum(w*ev(D,t) for w,t in zip(weights,nodes))==Q(1,56)
    assert sum(w*ev(L,t) for w,t in zip(weights,nodes))==0
    assert all(sum(w*t**(j+1)*ev(p,t) for w,t in zip(weights,nodes))==0
               for p in (D,L) for j in range(5))

print("Shifted Legendre derivative/ODE and actual two-dimensional scalar moment normalization.")

bare=[Q(j,17) for j in range(1,7)]
checked=0
for h in range(4):
    for jr in combinations(bare,h):
        head=list(jr)+[Q(j,19) for j in range(20,34-2*h)]
        m=len(head)
        assert m==14-h
        rest=[Q(0)]+[t for t in bare if t not in jr]
        def hull(rs):
            a=[Q(1)]
            for t in rs: a=mul(a,[-t,1])
            return a
        K=hull(head)
        J=hull(jr)
        F=hull(rest)
        # Normalize G'(0)=1; these illustrative root routes need not
        # be the roots of the actual Legendre derivative.
        F=smul(1/(horner(J,Q(0))*dx(F)[0]),F)
        U=[Q(4,3)]
        if 0<h<3: U=[-jr[0],Q(1)] # includes a true u(t)=0 at a J root
        m0,gamma,lam=Q(-3,7),Q(5,8),Q(-2,5)
        value=ev if direct else horner
        K0,J0,u0=(value(p,Q(0)) for p in (K,J,U))
        assert K0*J0*u0*gamma*m0*lam!=0
        V=[lam*K0/(u0*J0),Q(-2),Q(7,3),Q(-4,9)]
        assert len(V)-1 <= m-3
        if direct:
            denominators={t:prod(t-y for y in head if t!=y) for t in head}
            q2=sum(value(V,t)/(t*denominators[t]) for t in head)
        else:
            denominators={t:horner(dx(K),t) for t in head}
            # Obtain the same value by subtracting the simple-pole
            # expansion of V/K at 0, computed against those formal derivatives.
            reconstructed=[Q(0)]*m
            for t,kp in denominators.items():
                term=smul(value(V,t)/kp,hull(y for y in head if y!=t))
                reconstructed=add(reconstructed,term)
            assert reconstructed[:len(V)]==V and not any(reconstructed[len(V):])
            q2=sum(value(V,t)/(t*denominators[t]) for t in head)
        assert q2==-V[0]/K0
        q0=u0*m0/K0
        sig=q2/q0
        assert sig==-lam*K0/(u0*u0*J0*m0) and sig!=0
        delta0=-u0*u0*gamma*m0/(dx(F)[0]*K0)
        assert delta0==lam*gamma/sig and delta0!=0
        for t in jr:
            kp=denominators[t]
            u,f=value(U,t),value(F,t)
            q=u*m0/(t*kp); qw=-f*m0/(t*kp)
            delta=-u*u*gamma*m0/(f*kp)
            rs=gamma*t
            beta=Q(1,7)
            assert qw!=0 and t!=0 and f!=0
            assert (beta+delta)*rs*qw-(rs*q)**2==beta*rs*qw!=0
        checked+=1
assert checked==42
print(f"Exact simple-hull origin residue and signed two-amplitude Gram cancellation: {checked} routes.")
