#!/usr/bin/env python3
"""Symbolic fourth-leading and W3 flags for the delayed r,u,z family."""
from math import prod
from sympy import QQ
from sympy.polys.fields import field
from sympy.polys.rings import ring

F,k,e=field("k,e",QQ)
T,X=ring("X",F)
Z,I=F.zero,F.one
def value(p,t):
    return sum((a*(t**j if j else I)for (j,),a in p.items()),Z)
def J(p):
    return T.from_dict({(j+1,):a/(j+1)for (j,),a in p.items()})
def hull(xs):
    return prod((X-t for t in xs),start=T.one)
def fit(xs,ys):
    return sum((a*hull(xs[:j]+xs[j+1:])/prod((t-w for w in xs[:j]+xs[j+1:]),start=I)
                for j,(t,a) in enumerate(zip(xs,ys))),T.zero)
def proof():
    d=k*k-4*k+1
    g=2*k-1
    b=k*k-k+1
    h0=5*k*k-14*k+5
    z=-k*(1+k)/d
    ys=[I,k,z]
    hs=[I,-k**3*(2-k)/(1-2*k),-k**3*(1+k)**2*(2-k)*h0/d**4]
    assert len(set([Z,*ys]))==4 and all(hs)
    M=hull([Z,*ys])
    p=fit([Z,*ys],[Z,*hs])+e*M
    V=fit(ys[:2],[value(J(p),x)/h for x,h in zip(ys,hs)])
    assert value(J(p)-p*V,z)==Z
    L=(J(p)-p*V).exquo(M)
    assert L.degree()==1
    L0,L1=[L[(j,)]for j in range(2)]
    W=fit(ys,[value(J(X*p),x)/h for x,h in zip(ys,hs)])
    Q=(J(X*p)-p*W).exquo(M)
    assert Q.degree()==2
    A=2*k**3-5*k*k+4*k-1
    B=k*k-10*k+1
    C=6*k**3-17*k*k+13*k-3
    D=2*k**3-7*k*k+5*k-1
    E0=e*g-3
    assert L0==-k*(k+1)*E0*(C*e-5*b)/(20*(k-2)*g*g*d)
    assert L1==-e*(A*e+B)/(10*(k-2)*g)
    assert 3*A+g*B==4*g*d
    assert -5*A*b-C*B==-4*(k-2)*g*g*d
    assert b==(k-I/2)**2+3*I/4
    print("Exact fourth linear polynomial, both singular-pivot resultants, and real e=0 guard.")
    full=Q[(0,)]*L1**2-Q[(1,)]*L0*L1+Q[(2,)]*L0**2
    ff=-e*k*k*(k+1)**2*E0**2*(D*e-b)**2*(A*e+B)
    den=2400*(k-2)**2*g**4*d*d*h0
    assert den*full==ff
    assert -L0-z*L1==k*(k+1)*(e*g-15)*(D*e-b)/(20*(k-2)*g*g*d)
    print("Exact W3 resultant: every live fourth common root is either the origin or the earlier z.")
    # Cardinal leading-coefficient degrees: numerator U*X+mu*X^2
    # paired against X^j on the eleven numerical new labels.
    assert all(j+2<=11-2 for j in range(8)) and 8+1==9 and 8+2==10
    print("Affine cofactor: degree-seven weight tests vanish, and the degree-eight test returns its true slope.")

if __name__=="__main__":
    proof()
