#!/usr/bin/env python3
"""Exact transfer, target, and limiting-constant audit for p-3 exponent."""
import sympy as S
from fractions import Fraction as F
from math import prod, factorial, comb
from random import Random
from functools import lru_cache
R=S.Rational
p,u,v,a,x,y=S.symbols('p u v a x y')

leaf=()
def ext(t):return (t,)
def power(t,k):return t*k
def rootsum(t,s):return t+s
def order(t):return 1+sum(map(order,t))
def fac(t):return order(t)*prod(map(fac,t))
c=ext(leaf);d=ext(c)
trees=[
    (c,p*(p-1)*(p-2)),
    (power(c,2),2*p*(p-1)),(power(c,3),6*p),(power(c,4),24),
    (d,p*(p-1)),(rootsum(c,d),3*p),(rootsum(power(c,2),d),12),(power(d,2),6),
    (ext(power(c,2)),2*p),(ext(power(c,3)),6),(ext(d),p),
    (ext(rootsum(c,d)),3),(ext(ext(power(c,2))),2),(ext(ext(d)),1),
    (rootsum(c,ext(power(c,2))),8),(rootsum(c,ext(d)),4)]
def eq(lhs,rhs):assert S.cancel(lhs-rhs)==0
for t,a0 in trees:
    n=order(t)
    # p!/(n+p-5)! is a falling factorial of length 5-n.
    target=R(factorial(n),fac(t))*prod(p-i for i in range(5-n))
    eq(target,a0)
    for P in range(5,21):
        et=t
        for i in range(P-5):et=ext(et)
        assert order(et)==n+P-5
        assert fac(et)==fac(t)*factorial(n+P-5)//factorial(n)
        assert R(factorial(P),fac(et))==S.sympify(a0).subs(p,P)
print('All 16 symbolic scaled targets and extension factorials pass for p=5..20.')

# Path support and row cap, independently count maximal path sums.
# With b_i=A_ij=1, beta_j/p! = C(p-j, r) (one decreasing path per
# chosen set of r indices greater than j). Unit row sums give sharp count.
for P in range(5,21):
    r=P-5
    beta=[1]*P
    for _ in range(r):
        beta=[sum(beta[j+1:])for j in range(P)]
    assert beta==[comb(P-j-1,r)if P-j-1>=r else 0 for j in range(P)]
    assert all(z==0 for z in beta[5:])
    assert max(beta)<=P**r
print('Support and exact maximal path-count cap pass for p=5..20.')

# Independently check effective evaluations versus actual unary extensions.
rng=Random(103811)
for P in range(5,21):
    A=[tuple(F(rng.randint(-4,4),rng.randint(1,4))for j in range(i))for i in range(P)]
    b=[F(rng.randint(-4,4),rng.randint(1,4))for i in range(P)]
    mv=lambda z:tuple(sum(q*z[j]for j,q in enumerate(row))for row in A)
    def left(z):return [sum(z[i]*A[i][j]for i in range(j+1,P))for j in range(P)]
    beta=b[:]
    for i in range(P-5):beta=left(beta)
    assert all(z==0 for z in beta[5:])
    @lru_cache(None)
    def phi(t):
        if not t:return (F(1),)*P
        return tuple(prod(z)for z in zip(*(mv(phi(q))for q in t)))
    for t,a0 in trees:
        et=t
        for i in range(P-5):et=ext(et)
        assert sum(x*z for x,z in zip(beta,phi(t)))==sum(x*z for x,z in zip(b,phi(et)))
print('Exact rational effective-row evaluations equal unary-extended weights for p=5..20.')

# Error envelope coefficients: after p=5+y, all polynomials in x,y
# have nonnegative coefficients, so inequalities hold for p>=5,x>=0.
def nonneg(q):
    q=S.Poly(S.expand(q.subs(p,5+y)),x,y)
    assert all(z>=0 for z in q.coeffs())
Aerr=4*p*(1+x);Abound=3*p*(1+x);Uerr=8*p*(1+x)
nonneg(Aerr-2*(2+p*x+2+p*x))
nonneg(Abound-(2+p*x+Aerr/2))
nonneg(Uerr-(2+(p-1)*x+Aerr+Abound))
nonneg(8*p*(1+x)-(4+2*(p-1)*x+2*Abound))
nonneg(32*p*(1+x)-(8+3*p*x+4*(Aerr+Abound)))
eq(2*(16*p+64+16*p),128+64*p)

# Targets of a, U, P pairings, g moments, wU, and cubic clock moments.
a0=2-p*u
eq(2-(p-1)*u-a0,u)
eq(2*p*(p-1)-u*p*(p-1)*(p-2)-a0*p*(p-1),2*p*(p-1)*u)
eq(6*p-2*u*p*(p-1)-3*p*a0,p*(p+2)*u)
eq(p*(p-1)-2*p-(p-3)*p,0)
eq(2*p-6-(p-3)*2,0)
eq(p-3-(p-3),0)
eq((8-3*p*u-4*a0)/p,u)
eq(p*(p+2)-2*p*(p-1),p*(4-p))
print('All p-dependent uniform estimate coefficients and moment identities pass.')

L=6-2*p*(u+v)+p*(p-1)*u*v
T=6*p-2*p*(p-1)*(u+v)+p*(p-1)*(p-2)*u*v
eq(L.subs(u,2/p),2-2*v)
eq(L.subs(u,0).subs(v,3/p),0)
eq(S.diff(L,u).subs(v,2/(p-1)),0)
eq(S.diff(L,v).subs(u,2/(p-1)),0)
eq(T.subs({u:2/p,v:1}),2*(4-p))
eq(S.diff(T,v).subs(u,2/(p-1)),-2*p)
eq((3/p)/(9/(2*p*p)),2*p/3)
eq(1/(R(1,2)*6),R(1,3))
eq((6*p)**2-2*p*(p-1)*24,-12*p*(p-4))
# All listed nonzero for p>=5.
for P in range(5,21):
    assert all(S.sympify(q).subs(p,P)!=0 for q in [p*(4-p),2*(4-p),-2*p,
                    4-p,-12*p*(p-4),1-3/p,-2*p/3])
print('All limiting constants and nonzero obstructions pass symbolically.')
