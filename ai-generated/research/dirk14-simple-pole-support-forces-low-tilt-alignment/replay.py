from fractions import Fraction as F
from math import prod
def test(n,shift,powQ):
    x=[F(i,n+1) for i in range(1,n+1)]
    t=F(-1,7); Q=lambda X:X-t; P=lambda X:prod(X-F(a,17) for a in (-4,-3,-2,-1))
    G=lambda X:prod(X-u for u in x)
    der=[prod(u-v for v in x if u!=v) for u in x]; L=[Q(u)**powQ for u in x]
    mu=[a/d for a,d in zip(L,der)];g=[P(u)/Q(u) for u in x];f=[(u-shift)*v for u,v in zip(x,g)]
    assert all(sum(b*u**j for b,u in zip(mu,x))==0 for j in range(11))
    assert sum(b*v for b,v in zip(mu,g))==0
    r=sum(b*v*v for b,v in zip(mu,f))
    h=F(1) if powQ==1 else Q(t)
    assert r==-h*(t-shift)**2*P(t)**2/G(t)
    return r
t=F(-1,7);eta=F(1,15)
assert test(13,t,1)==0
r=test(13,eta,1);assert r
assert test(14,eta,2)==0
print('13 aligned: eleven original scalar moments and both marked moments equal zero')
print('13 unaligned: exact separated square residual',r)
print('14 unaligned: eleven scalar moments and both marked moments equal zero (moment subsystem only)')
