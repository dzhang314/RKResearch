"""Exact scalar replay of the normalized Jacobi membership and beta checks."""
from fractions import Fraction as F
from math import factorial as fact

def beta(i,j):return F(fact(i)*fact(j),fact(i+j+1))
K=(0,1,-27,225,-825,1485,-1287,429)
for j in range(6):
    assert sum(c*beta(i+j,1) for i,c in enumerate(K))==0
for b in range(6,11):
    k=b-5
    q=[F(0),F(1)]
    for i in range(1,5):
        q.append(q[-1]*F((i-5)*(i+b),i*(i+1)))
    assert all(q[1:])
    for j in range(4):
        assert sum(c*beta(i+j,k) for i,c in enumerate(q))==0
    q += [F(0),F(0)]
    B=F(-27)-q[2]
    L,E={},{}
    for i in range(1,6):
        L[i]=F(i*(i+1)**2*(i+2)*K[i+2])/q[i]
        E[i]=F((i+1)*(i+2))*(K[i+2]-q[i+2]-B*q[i+1])/q[i]
    assert L[1]==2700
    for i in range(1,5):
        assert (i+b)*L[i+1]==(i+10)*L[i]
    for i in (1,2):
        assert E[i+3]-3*E[i+2]+3*E[i+1]-E[i]==0
print('PASS: reverse Jacobi six zero moments, all five formal Q shapes, and Jacobi membership residuals')
