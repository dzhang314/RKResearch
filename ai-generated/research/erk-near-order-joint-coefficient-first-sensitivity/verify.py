#!/usr/bin/env python3
"""Exact supplemental identities for the joint coefficient/first-derivative bound."""
from fractions import Fraction as Q
from math import factorial
import sympy as S

# The new estimate replaces M^2 by H1 in the same effective coefficient.
h,N=S.symbols('h N',integer=True,positive=True)
p=h+N+2;r=h+3
assert S.expand((p-r)+(h-1)-(p-4))==0

# Explicit finite check of the generic remaining-chart count and all grade budgets.
counts=0
for p in range(7,102,2):
    m=(p-1)//2;q=m-1
    allowed={e:[] for e in (0,1,2)}
    for h in range(2,p-3):
        N=p-h-2
        for e in (0,1,2):
            if h>q or N>=q+e+1: continue
            allowed[e].append((h,N))
    assert not allowed[0]
    assert allowed[1]==[(m-1,m)]
    assert allowed[2]==([(m-2,m+1)] if m-2>=2 else [])+[(m-1,m)]
    h=m-1;N=m
    # Actual complete root masks for one nonendpoint at zero/one swapped.
    def beta(i,j):return Q(factorial(i)*factorial(j),factorial(i+j+1))
    assert beta(h+2,N-1)/beta(h+1,N-1)==Q(h+2,p)
    assert beta(h+1,N)/beta(h,N)==Q(h+1,p)
    # Effective mixed and terminal tall-vector square order budgets (including p7).
    r=h+3
    assert (h-1)+1+2+1==r
    assert h+1+1+1==r
    assert (h+2)+N==p
    assert 2*(h+2)-1==p
    counts+=1
print(f'Effective edge exponent, {counts} odd size reductions, beta means and reused square/mixed grades checked.')

# Distributive identity for lower/upper cap expressions; exact exponent bookkeeping.
for x in range(6):
 for X in range(x,6):
  for y in range(6):
   for Y in range(y,6):
    assert max(x,y,min(X,Y))==min(max(x,Y),max(X,y))
for p in range(5,21):
    m=Q(p-4,2)
    if p%2:
        assert Q(p-4,2)==m
        assert Q(2*(p-4),2)==p-4
        if p>=7:
            assert Q(p-3,2)-m==Q(1,2)
            assert (p-4)-(p-5)==1
    else:
        assert (p-2)//2-1==m
print('Exact lattice identity and both construction exponent scales checked.')

# The chosen two-singleton construction attains its H1 upper pole at ALL orders.
h,N,a,d,X,Y=S.symbols('h N a d X Y')
p=h+N+2
L=a*a*d*d*X*(X-a)*(X-d)-d*d*(1-a)*Y*Y*(X-d)+(1-a)*(1-d)*(a+d)*Y*Y*(Y-a)
def E(poly,r,s):
    return S.cancel(sum(c*r/(r+j)*S.rf(r+1,i+j)/S.rf(r+s+1,i+j)
                        for (i,j),c in S.Poly(poly,X,Y).terms()))
a0=h*N*(h+1)/(h*N*(p+1)-1);d0=(h+1)/p
K=E(L,h-1,N).subs({a:a0,d:d0},simultaneous=True)
P=N**3*h*h*(h-1)+N*N*h*(h-1)*(h-2)+N*h*(h*h+h+6)+h-1
T=N*h*(h+1)**2*(N*N*h+2*N*h-1)*P/((h+N)*(h+N+1)*p**3*(h*N*(p+1)-1)**3)
assert S.factor(K)==S.factor(T)
u,v=S.symbols('u v')
assert all(c>0 for c in S.Poly(P.subs({h:u+2,N:v+2}),u,v).coeffs())
print('General two-singleton cubic moment K1 is strictly positive (symbolic factor and positive coefficients).')
