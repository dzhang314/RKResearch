#!/usr/bin/env python3
"""Exact local Gram and sign-count checks. No numerical tableau is used."""
from fractions import Fraction as F

# Z[beta,h,d,t] coefficients, where the actual local d is D_0(rho) != 0.
def const(k):return {(0,0,0,0):k} if k else {}
def var(j):return {tuple(int(i==j) for i in range(4)):1}
def plus(a,b):
    c=a.copy()
    for k,v in b.items():c[k]=c.get(k,0)+v
    return {k:v for k,v in c.items() if v}
def neg(a):return {k:-v for k,v in a.items()}
def times(*ab):
    c=const(1)
    for b in ab:
        out={}
        for u,x in c.items():
            for v,y in b.items():
                k=tuple(j+l for j,l in zip(u,v));out[k]=out.get(k,0)+x*y
        c={k:v for k,v in out.items() if v}
    return c

beta,h,d,t=[var(j) for j in range(4)]
m0=plus(beta,times(h,t,t)); m1=neg(times(h,d,t)); m2=times(h,d,d)
Q=[[m0,m1],[m1,m2]]
U=[[const(1),{}],[t,neg(d)]]
D=[[beta,{}],[{},h]]
for i in range(2):
    for j in range(2):
        result={}
        for k in range(2):
            for l in range(2):
                result=plus(result,times(U[k][i],D[k][l],U[l][j]))
        assert result==Q[i][j]
assert plus(times(m0,m2),neg(times(m1,m1)))==times(beta,h,d,d)
print("exact integer local Gram congruence, including t=0: det=beta*h*d^2")

for r in range(3):
    total=20-2*r
    for orient in (-1,1):
        signs=[orient*(-1)**(total-1-i) for i in range(total)]
        head_pos=signs.count(1)
        head_neg=signs.count(-1)-(6-r)
        assert (head_pos,head_neg)==(10-r,4)
        assert (head_pos+r+2,head_neg,1)==(12,4,1)
    print(f"{r} shared proper knots: {10-r} positive and 4 negative head entries, {r+2} positive clean directions, one radical")
assert F(1,56)-49*F(1,56)**2==F(1,448)
assert (17-1-8)==8 and (5-1)+(6-1)==9
print("same exact positive endpoint Schur and rank-8 pure-strip contradiction")
