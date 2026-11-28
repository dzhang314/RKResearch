"""Exact saturation of the no-early-contact true tail slope loss."""
from tail_slope_model import *
from functools import lru_cache

def division(A,B):
    n=B.degrees()[2]
    L=inv_constant(coeff(B,2,n))
    v=zero
    while A and A.degrees()[2]>=n:
        m=A.degrees()[2]
        q=red(coeff(A,2,m)*L)*g**(m-n)
        v+=q
        A=red(A-q*B)
        assert not A or A.degrees()[2]<m
    return v,A

def quotient(A,B):
    v,w=division(A,B)
    assert not w and red(v*B)==A
    return v

def gcd(A,B):
    while B:
        A,B=B,division(A,B)[1]
    if not A:return A
    return red(A*inv_constant(coeff(A,2,A.degrees()[2])))

@lru_cache(None)
def project(front):
    R,coef,tc,sc,gs=model(front)
    a0,a1,b0,b1,b2=coef
    A0,B0,Jx,Jc=tc
    A,B,a,b,ha,hb,m,Delta,H4,x,c,k,la,lb=gs
    assert gcd(a0,a1)==g
    f=red(g**4*la*lb*(x-a)*(x-b)*(c-a)*(c-b))
    Z=quotient(R,f)
    assert R.degrees()[2]==35 and Z.degrees()[2]==19
    assert red(f*Z)==R
    print(front,'exact C0/C1 gcd gamma; full raw35, true gamma/early/clock guard factors, residual19',flush=True)
    return Z
