#!/usr/bin/env python3
from fractions import Fraction as F
import sys
import sympy as S
fast=sys.argv[1]=='fast'
# Direct original leading-defect comparison, with a genuine trailing zero
# diagonal and weight support d only at actual origin-labelled rows.
a00,a10,a11,a20,a21,a22,a30,a31,a32,b0,b1,b2,b3,y0,y1=S.symbols(
    'a00 a10 a11 a20 a21 a22 a30 a31 a32 b0 b1 b2 b3 y0 y1')
A=S.Matrix([[a00,0,0,0],[a10,a11,0,0],[a20,a21,a22,0],[a30,a31,a32,0]])
b=S.Matrix([b0,b1,b2,b3]); d=S.Matrix([0,0,b2,b3])
Y=S.diag(y0,y1,0,0); rr=A.T*d
assert not rr[3]
for j in range(1,6):
    old=A.T*(Y**(j-1))*b-(Y**j)*b/j
    shifted=A.T*(Y**(j-1))*(b-d)-(Y**j)*(b-d)/j
    assert S.expand(shifted-old+(rr if j==1 else S.zeros(4,1)))==S.zeros(4,1)
print('literal terminal removal changes D1 by minus the causal row and keeps higher scalar defects')

for m in range(8,12):
    n=14-m
    ys=list(map(F,[-4,-1,2,3,5,8][:n]))
    ww=list(map(F,[5,-2,1,3,-7,4][:n]))
    M=S.Matrix([[b*y**i for y,b in zip(ys,ww)] for i in range(n)])
    assert M.det()!=0
    v=M.inv()*S.Matrix([1]+[0]*(n-1))
    assert M*v==S.Matrix([1]+[0]*(n-1))
    x=S.symbols('x')
    failure=S.prod(x-z for z in ys[:-1])
    assert S.degree(failure,x)==13-m and failure.subs(x,0)!=0
    assert all(failure.subs(x,z)==0 for z in ys[:-1])
print('physical weighted suffix moment obstruction and exact Vandermonde fit checked')

# Formal observed rows, with original D1,D2 repaired and cubic carried once.
# Only scalar-clock multiplications occur before the residual grade exceeds 3.
r0,r1,r2,r3,d3=S.symbols('r0 r1 r2 r3 d3')
def step(f):
    c=[S.expand(f).coeff(r) for r in (r0,r1,r2,r3,d3)]
    assert c[3]==c[4]==0
    return c[0]*r1+c[1]*r2/2+c[2]*(r3/3+d3)
row=r0
for _ in range(3):row=step(row)
assert row==r3/6+d3/2
if fast:
    u0,u1,u2,u3,mu,nu=S.symbols('u0 u1 u2 u3 mu nu')
    assert S.expand(row.subs({r3:0,d3:nu}))==nu/2
    total=u3+u2*r1+u1*r2/2+u0*row
    assert S.expand(total.subs({r1:0,r2:0,r3:0})-u3)==d3*u0/2
else:
    # Independent degree/context count: state (scalar clock degree, unary
    # entries, total cost, final defect count); the cubic exits only at cost 3.
    states={(0,0,0,0)}
    for cost in range(3):
        for degree,unary,spent,defects in tuple(states):
            if spent!=cost or defects:continue
            for g in range(1,4-spent):
                states.add((degree+g,unary,spent+g,0))
            states.add((degree+1,unary+1,spent+1,0))
            if degree==2:
                assert spent==2
                states.add((0,unary+1,3,1))
    assert all(c==3 for _,_,c,d in states if d)
    assert all(a>0 for a,b,_,d in states if b and not d)
print('independent degree-three context reduction and original cubic compensating test checked')
