#!/usr/bin/env python3
from itertools import combinations
from math import prod
import sympy as S
x=S.symbols("x")
D=1-27*x+225*x**2-825*x**3+1485*x**4-1287*x**5+429*x**6
J={j:S.Poly(S.jacobi(j,1,1,2*x-1),x).monic().as_expr()
   for j in range(3,7)}
assert S.expand(J[6]*429-D)==0
assert S.expand(x*J[4]-J[5]-J[4]/2-S.Rational(2,33)*J[3])==0
assert S.expand(x*J[5]-J[6]-J[5]/2-S.Rational(35,572)*J[4])==0
assert S.gcd(D,J[5])==1
p=1237
assert S.isprime(p)
Dcoef=(1,-27,225,-825,1485,-1287,429)
roots=[t for t in range(p) if sum(a*pow(t,j,p) for j,a in enumerate(Dcoef))%p==0]
assert roots==[184,435,507,731,803,1054]
vals=[]
for t in roots:
    for n in range(6):
        for A in combinations([0]+roots,n):
            coeffs=[1]
            for u in A:
                new=[0]*(len(coeffs)+1)
                for j,a in enumerate(coeffs):
                    new[j]=(new[j]-u*a)%p
                    new[j+1]=(new[j+1]+a)%p
                coeffs=new
            v=sum(a*pow(t,j+2,p)*pow(j+2,-1,p) for j,a in enumerate(coeffs))%p
            assert v,(t,A)
            vals.append(v)
assert len(vals)==720 and prod(vals)%p==708
j,k,t,T,e=S.symbols("j k t T e")
B=((j+2)*k-1)*t+(j+3-T)*e
assert S.expand(B.subs(e,-k*t)-t*((T-1)*k-1))==0
assert S.expand(B.subs(j,j+1)-B-k*t-e)==0
print("exact Jacobi leakage, 720 root/divisor contacts (product 708 mod 1237), and active-zero slope passed")
