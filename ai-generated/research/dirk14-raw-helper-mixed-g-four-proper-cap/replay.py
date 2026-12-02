#!/usr/bin/env python3
"""Exact ODE and deletion resultant, entirely over rational polynomials."""
from flint import fmpq_mpoly_ctx
from itertools import permutations
from math import prod

C=fmpq_mpoly_ctx.get(["rho","s","z"])
rho,s,z=C.gens()
q=[0,0,0,-120,90*(rho+3),-18*(rho+3)*(rho+4),
   (rho+3)*(rho+4)*(rho+5)]

# 6 rho q = ((rho-5)Y+2) q' + Y(Y-1) q''.
for j in range(7):
    nxt=q[j+1] if j<6 else 0
    assert 6*rho*q[j]==j*(rho-5+j-1)*q[j]+(j+1)*(2-j)*nxt
assert q[3]==-120
assert sum(j*q[j] for j in range(1,7))==6*rho*(rho-2)*(rho-1)
print("The exact nonmonomial primitive recurrence and origin order three have no remaining coefficient poles.")

p=[(i+2)*(i+1)*q[i+2] for i in range(1,5)]  # q''/Y
f=[(i+2)*q[i+2]-s*((p[i-1] if i else 0)-(p[i] if i<4 else 0))
   for i in range(5)]  # (q'-s(Y-1)q'')/Y
assert f[4]==6*(1-5*s)*q[6]
P=sum(a*z**i for i,a in enumerate(f))
U=[sum(f[j]*z**(j-i-1) for j in range(i+1,5)) for i in range(4)]
# Coefficient incidence (Y-z)U = P4(Y)-P4(z).
assert U[3]==f[4]
for j in range(1,4):
    assert U[j-1]-z*U[j]==f[j]
assert -z*U[0]==f[0]-P
T=[0,*[a/(i+2) for i,a in enumerate(U)]]
A=[[0,*p],[*p,0],[0,*U],[*U,0],T]
D=sum((-1)**sum(v[i]>v[j] for i in range(5) for j in range(i+1,5))*
      prod(A[i][v[i]] for i in range(5)) for v in permutations(range(5)))
assert D.degrees()==(15,3,8)
R=P.resultant(D,2)
expect=37131929274565927966219016601600000000*rho**2*(rho-2)**2*(
       5*s-1)**12*(rho+5)**14*(rho+4)**16*(rho+3)**18
assert R==expect
print("The exact original deletion coefficients and sparse resultant force the sole guarded rho=2.")

# At rho=2, q = 30 Y^3 (Y-1)^2 (7Y-4), with exact derivative zero at 1.
assert [-120,90*5,-18*5*6,5*6*7]==[-120,450,-540,210]
assert 3*(-120)+4*450+5*(-540)+6*210==0
print("The sole guarded primitive puts the actual helper on a proper donor root.")
print("Thus no mixed-D2 two-pair completion in the tested four-proper-donor timing.")
