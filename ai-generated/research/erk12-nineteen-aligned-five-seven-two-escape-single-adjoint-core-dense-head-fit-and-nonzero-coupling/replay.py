#!/usr/bin/env python3
import sympy as S
x,n0,n1,gamma,omega=S.symbols("x n0 n1 gamma omega")
ms=S.symbols("m0:4")
N=n0+n1*x
M=sum(v*x**k for k,v in enumerate(ms))
def columns(items):
    return S.Matrix(5,5,lambda j,k:S.Poly(items[k],x).nth(j))
A=columns([N*x**j for j in range(4)]+[M]).det()
assert S.cancel(A-n1**4*M.subs(x,-n0/n1))==0
B=columns([n0*x**j for j in range(4)]+[x*M]).det()
assert S.expand(B-n0**4*ms[3])==0
print("exact affine and constant marker span determinants")
u=S.symbols("u")
hs=S.symbols("h0:8")
for n,c in [(7,gamma),(8,omega)]:
    # Leading Laurent term of a Cauchy function with given monic denominator
    # and exactly the n−1 preceding moment cancellations.
    Q=1+sum(hs[j]*u**(j+1)for j in range(n))
    assert S.series(c*u**n/Q,u,0,n+1).removeO()==c*u**n
D=132*x**5-330*x**4+300*x**3-120*x**2+20*x-1
assert S.gcd(x*D,S.diff(x*D,x))==1
assert S.Poly(D,x).count_roots(0,1)==5
print("fixed marker roots and seven/eight-pole leading moment normalizations")
