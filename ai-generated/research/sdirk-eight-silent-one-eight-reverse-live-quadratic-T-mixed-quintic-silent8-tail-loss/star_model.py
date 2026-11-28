"""Exact polynomial quotient and finite product helpers."""
from base_model import *
from functools import lru_cache
from itertools import combinations

def quot_any(A,B):
    # Exact single-divisor division over Q(t,u), lex (r,gamma,s).
    def lead(P):
        Ie=max((r,j,s) for _,_,j,r,s in P.to_dict())
        a=C.from_dict({(t,u,0,0,0):v for (t,u,j,r,s),v in P.to_dict().items() if (r,j,s)==Ie})
        return Ie,a
    e,b=lead(B); bi=inv_constant(b)
    Q=zero; X=A
    while X:
        x,a=lead(X)
        if any(i<j for i,j in zip(x,e)):
            return None
        j,k,l=[i-j for i,j in zip(x,e)]
        t0=red(a*bi)*r**j*g**k*s**l
        Q+=t0
        X=red(X-t0*B)
        assert not X or lead(X)[0]<x
    assert red(Q*B)==A
    return Q

def prod(xs):
    z=one
    for x in xs:z=red(z*x)
    return z
