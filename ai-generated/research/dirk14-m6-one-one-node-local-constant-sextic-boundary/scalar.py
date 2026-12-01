#!/usr/bin/env python3
"""Padded exact first-three sextic resultant; independent integer evaluations."""
from flint import fmpz_mpoly_ctx
from sympy import Poly, Rational, Symbol, ZZ

D=[1,-27,225,-825,1485,-1287,429]
r,u=fmpz_mpoly_ctx.get(["r","u"]).gens()
H=1+r*r-4*r
g=-r*(1+r)
Lambda=3*g**4*H**2-4*(1+r)*g**3*H**3+6*r*g*g*H**4
G=sum(d*((2*r-1)*r**j-r**3*(2-r))*u**j for j,d in enumerate(D))
F=sum(d*((2*r-1)*g**j*H**(6-j)-Lambda)*u**j for j,d in enumerate(D))
R0=G.resultant(F,"u").to_dict()
assert all(b==0 for a,b in R0)
x=Symbol("r")
R=Poly.from_dict({(a,):int(v) for (a,b),v in R0.items()},x,domain=ZZ)
assert R.degree()==120
def determinant(A):
    A=[r[:] for r in A];sign=1;prev=1;n=len(A)
    for k in range(n-1):
        t=next((i for i in range(k,n) if A[i][k]!=0),None)
        if t is None:return 0
        if t!=k:
            A[k],A[t]=A[t],A[k];sign=-sign
        v=A[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                num=v*A[i][j]-A[i][k]*A[k][j]
                q,rem=divmod(num,prev)
                assert rem==0
                A[i][j]=q
            A[i][k]=0
        prev=v
    return sign*A[-1][-1]
def coefficients(t):
    h=1+t*t-4*t
    a=-t*(1+t)
    f=3*a**4*h**2-4*(1+t)*a**3*h**3+6*t*a*a*h**4
    return ([d*((2*t-1)*t**j-t**3*(2-t)) for j,d in enumerate(D)],
            [d*((2*t-1)*a**j*h**(6-j)-f) for j,d in enumerate(D)])
for t in range(-60,61):
    Gt,Ft=coefficients(t)
    M=[[0]*12 for _ in range(12)]
    for i in range(6):
        M[i][i:i+7]=Gt[::-1]
        M[i+6][i:i+7]=Ft[::-1]
    assert determinant(M)==R.eval(t)
print("121 independent padded integer evaluations certify degree-120 resultant")

forbidden=Poly((x+1)**2*(x-2)**6*(2*x-1)**12*x**18*(x-1)**20,x,domain=ZZ)
S=R.exquo(forbidden).primitive()[1]
assert S.degree()==62 and S.gcd(S.diff()).degree()==0 and S.gcd(forbidden).degree()==0
def coefficient_at_six(T):
    return Poly.from_dict({(a,):int(v) for (a,b),v in T.to_dict().items() if b==6},x,domain=ZZ)
assert S.gcd(coefficient_at_six(G)).degree()==0 and S.gcd(coefficient_at_six(F)).degree()==0
assert S.gcd(Poly(3*x*x-7*x+3,x,domain=ZZ)).degree()==0
# Count each bounded real ratio exactly, no floating root selection.
bounds=[(-75000,-74000),(-14,-13),(313,314),(354,355),(393,394),(433,434),
        (452,453),(2208,2209),(2307,2308),(2538,2539),(2824,2825),(3186,3187)]
isolated=S.intervals(eps=Rational(1,10**8),fast=True)
assert len(isolated)==len(bounds)
for (lo,hi),((l,r),m) in zip(bounds,isolated):
    a,b=Rational(lo,1000),Rational(hi,1000)
    assert S.eval(a)!=0 and S.eval(b)!=0 and a<l<=r<b and m==1
print("squarefree degree 62; 12 isolated real ratios; both u-leads guarded; no zero-head quartic pole")
print("ratio brackets in thousandths",bounds)
