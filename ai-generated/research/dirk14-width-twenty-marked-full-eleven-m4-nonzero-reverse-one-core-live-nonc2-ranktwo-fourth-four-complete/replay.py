#!/usr/bin/env python3
from itertools import combinations
from math import isqrt
import sympy as s

x,a,y,t=s.symbols("x a y t")
L=lambda n:s.legendre(n,2*x-1)
K6=s.cancel((L(6)-L(7))/(1-x))
K7=s.cancel((L(7)-L(8))/(1-x))
D6=[2,-96,1080,-4800,9900,-9504,3432]
assert K6 == s.expand(sum(v*x**i for i,v in enumerate(D6)))
p=40849
assert all(p % d for d in range(2,isqrt(p)+1))
roots=[10540,20031,30959,32165,32431,40415]
def ev(P,u):
    r=0
    for v in reversed(P):
        r=(r*u+v)%p
    return r
assert D6[-1]%p and len(set(roots))==6
assert all(u not in (0,1) and ev(D6,u)==0 and
           ev([i*D6[i] for i in range(1,7)],u)!=0 for u in roots)
def poly(R):
    P=[1]
    for r in R:
        Q=[0]*(len(P)+1)
        for i,v in enumerate(P):
            Q[i]=(Q[i]-r*v)%p
            Q[i+1]=(Q[i+1]+v)%p
        P=Q
    return P
product=1
count=0
for k in range(5):
    for R in combinations(roots,k):
        P=poly(R)
        for u in roots:
            if u in R:continue
            d=[sum(v*pow(u,i+m+1,p)*pow(i+m+1,-1,p)
                   for i,v in enumerate(P))%p for m in (0,1)]
            assert d[0] or d[1]
            product=product*(d[0] or d[1])%p
            count+=1
assert (count,product)==(186,37548)
print("186 fixed weighted-degree-six primitive pairs, product 37548 modulo 40849.")

# Exact polynomial in x,a; division by x-a is an identity before specializing a.
num=K6.subs(x,a)*K7-K7.subs(x,a)*K6
R,rem=s.div(num,x-a,x)
assert s.expand(rem)==0
R=s.Poly(R.subs(x,a*y),y,a,domain=s.QQ).primitive()[1].as_expr()
assert s.degree(R,y)==6 and s.degree(R,a)==12
def remainder_coefficients(T):
    coeffs=[]
    for value in s.Poly(s.rem(R,T,y),y).all_coeffs():
        p0=s.Poly(value,a,t,domain=s.QQ)
        if p0.is_zero:continue
        # Only rational constant factors, then a guarded nonzero power of a.
        p1=p0.clear_denoms()[1].primitive()[1]
        m=min(monomial[0] for monomial,c in p1.terms())
        coeffs.append(s.cancel(p1.as_expr()/a**m))
    return coeffs
c2=remainder_coefficients(y**2-y+s.Rational(1,6))
g=s.Poly(c2[0],a,domain=s.QQ)
for c in c2[1:]:g=g.gcd(s.Poly(c,a,domain=s.QQ))
assert g.degree()==0
c3=remainder_coefficients(y**3+t*y**2-(t+s.Rational(9,10))*y+
                          t/6+s.Rational(1,5))
assert s.groebner(c3,a,t,order="grevlex",domain=s.QQ,method="f5b").polys == [s.Poly(1,a,t,domain=s.QQ)]
print("Degree-two arbitrary-pencil exact gcd one; degree-three rational Groebner basis [1].")
