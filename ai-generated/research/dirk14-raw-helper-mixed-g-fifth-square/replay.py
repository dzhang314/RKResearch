#!/usr/bin/env python3
"""Original affine/quadratic primitive budgets, polynomial determinant, fifth square."""
from itertools import permutations
from math import prod
from flint import fmpq_mpoly_ctx, fmpq
from sympy import Poly, Rational, cancel, expand, symbols

Y,A,B,C,E=symbols("Y A B C E")
def rem(f,m):
    return Poly(f,Y).rem(Poly(m,Y)).as_expr()
def J(f):
    p=Poly(f,Y).integrate()
    return p.as_expr()-p.eval(0)
m=Y**3-A*Y**2+B*Y-C
i=J(Y*m)
inv=(Y**2-A*Y+B)/C
assert rem(Y*inv-1,m)==0
cands=[cancel(i/Y),cancel(i/Y**2),
       Rational(1,5)*Y**2-A*Y/4+B/3-C*inv/2,
       Y/5-A/4+B*inv/3-C*rem(inv*inv,m)/2]
want=[(8*B-3*A*A)/60,-A/20,Rational(-3,10),-B/(6*C)]
for p,e in zip(cands,want):
    assert cancel(Poly(rem(p,m),Y).nth(2)-e)==0
n=Y**4-A*Y**3+B*Y**2-C*Y+E
i=J(Y*n)
vinv=(-Y**3+A*Y**2-B*Y+C)/E
assert rem(Y*vinv-1,n)==0
v=Y*Y/6-A*Y/5+B/4-C*vinv/3+E*rem(vinv*vinv,n)/2
assert cancel(Poly(rem(cancel(i/Y**2),n),Y).nth(3)+A/30)==0
assert cancel(Poly(rem(v,n),Y).nth(3)+C/(6*E))==0
print("All four exact monomial leading tests and the two full-hull coefficients verified.")

K=fmpq_mpoly_ctx.get(["rho","s","t","z"])
r,s,t,z=K.gens()
q=[0,0,0,-120,90*(r+3),-18*(r+3)*(r+4),(r+3)*(r+4)*(r+5)]
for j in range(7):
    nxt=q[j+1] if j<6 else 0
    assert 6*r*q[j]==j*(r-5+j-1)*q[j]+(j+1)*(2-j)*nxt
p=[(i+2)*(i+1)*q[i+2] for i in range(1,5)]
f=[(i+2)*q[i+2]-s*(p[i-1] if i else 0)-t*(p[i] if i<4 else 0)
   for i in range(5)]
assert f[4]==6*(1-5*s)*q[6]
P=sum(a*z**i for i,a in enumerate(f))
U=[sum(f[j]*z**(j-i-1) for j in range(i+1,5)) for i in range(4)]
assert U[3]==f[4] and -z*U[0]==f[0]-P
for j in range(1,4): assert U[j-1]-z*U[j]==f[j]
T=[0,*[a/fmpq(i+2) for i,a in enumerate(U)]]
M=[[0,*p],[*p,0],[0,*U],[*U,0],T]
D=sum((-1)**sum(u[i]>u[j] for i in range(5) for j in range(i+1,5))*
      prod(M[i][u[i]] for i in range(5)) for u in permutations(range(5)))
R=P.resultant(D,3)
assert R.degrees()==(52,14,2,0)
h=5*(r+1)*(s+t)-r+2
assert R==37131929274565927966219016601600000000*r**2*h**2*(
       5*s-1)**12*(r+5)**14*(r+4)**16*(r+3)**18
assert sum(f)==-6*r*(r-1)*h
print("Exact independent-intercept deletion resultant binds the extra ODE root to an earlier physical label.")

b,H,Qp,Sv,pv,LamF,a=symbols("b H Qp S p lambdaF a")
Ls=b*Qp-H*Sv
lhs=b*LamF*(Ls+a*(H-b*pv))
assert expand(lhs-(LamF*a*b+Sv*Ls)*(H-b*pv)-Ls*Ls-b*Ls*(LamF-Qp+Sv*pv))==0
print("The original fifth scalar/self and both marked equations give the undivided square.")
print("No fifth completed proper group after four live pools before a raw helper under these transfers.")
