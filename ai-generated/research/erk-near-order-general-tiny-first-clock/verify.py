#!/usr/bin/env python3
"""Exact exponent, tail moments and support checks."""
from math import prod
import sympy as S
R=S.Rational
p=S.Symbol('p')
q=(8*p-15)/15;e=3*(q-1)/2
assert S.simplify(e-(4*p-15)/5)==0
assert S.simplify(2*(q-1)-(p-4)-p/15)==0
assert S.simplify(e-(p-4-(q-1)/2)-p/15)==0
assert S.simplify((4*(p-4)+1)/5-e)==0
for P in range(6,21):
    assert q.subs(p,P)>2 and e.subs(p,P)>1
for P,q0,a0 in [(8,R(59,21),3),(9,R(23,7),2)]:
    s0=(q0-1)/2;e0=3*s0
    assert q0>2 and q0<(P-2)/2
    assert e0-1>1 and P-4-4*s0>0
    assert P-3-7*s0==-R(4,a0)
    assert s0*a0>=1
    assert q.subs(p,P)>q0
assert R(19,21)*3>2
assert 1-2*R(8,7)==-R(9,7)
print('All general and improved exponent inequalities pass symbolically.')

leaf=()
def ext(t,n=1):
    for _ in range(n):t=(t,)
    return t
def order(t):return 1+sum(map(order,t))
def fac(t):return order(t)*prod(map(fac,t))
def addleaf(t,q):return t+(leaf,)*q
W=ext(leaf,5);X=ext(leaf,6)
assert order(W)==6 and order(X)==7
for j in range(4):assert R(120,fac(addleaf(W,j)))==R(1,6+j)
for j in range(3):assert R(720,fac(addleaf(X,j)))==R(1,7+j)
Ac2=ext((leaf,leaf));assert fac(Ac2+Ac2)==63
Ac3=ext((leaf,leaf,leaf))
assert order(Ac3)==5 and order(addleaf(Ac3,3))==8
print('All chain-power and square-moment tree factorials pass.')

z=S.Symbol('z')
for L,a in [(3,2),(4,2),(3,3),(2,4)]:
    H=S.Matrix(L,L,lambda i,j:R(1,a+i+j+1))
    minors=[H[:k,:k].det()for k in range(1,L+1)]
    assert all(x>0 for x in minors)
    print('Hankel L,a',L,a,'leading minors',*map(str,minors))
    if L<=3:
        c=H.inv()*S.Matrix([-R(1,a+L+i+1)for i in range(L)])
        poly=z**L+sum(c[i]*z**i for i in range(L))
        assert all(S.integrate(z**(a+i)*poly,(z,0,1))==0 for i in range(L))
        assert S.Poly(poly,z).count_roots(0,1)==L
        assert S.discriminant(poly,z)>0
        print('  monic recovery polynomial',S.factor(poly))

# Exact signed moment identities with symbolic tail nodes and weights.
for L,a in [(3,2),(4,2),(3,3),(2,4)]:
    c=S.symbols(f'c0:{L}');b=S.symbols(f'b0:{L}')
    m=lambda q:sum(bi*ci**q for bi,ci in zip(b,c))
    V=S.Matrix(L,L,lambda i,j:c[j]**i)
    H=S.Matrix(L,L,lambda i,j:m(a+i+j))
    assert all(S.expand(x)==0 for x in H-V*S.diag(*(bi*ci**a for bi,ci in zip(b,c)))*V.T)
    if L<=3:
        Q=S.Poly(prod(z-ci for ci in c),z)
        for i in range(L):
            assert S.expand(sum(Q.nth(k)*m(a+i+k)for k in range(L+1)))==0
    else:
        f=S.Poly(prod(z-ci for ci in c[1:]),z)
        v=S.Matrix([f.nth(i)for i in range(L)])
        assert S.expand((v.T*H*v)[0]-b[0]*c[0]**a*f.eval(c[0])**2)==0
print('Signed node Hankel, recurrence and cubic isolation identities pass.')

# Full tableau support identities used in the two special orders.
for P in (8,9):
    A=S.zeros(P)
    for i in range(P):
        for j in range(i):A[i,j]=S.Symbol(f'a{i+1}{j+1}')
    c=A*S.ones(P,1);d=A*c;V=A**2*d;W=A*V;X=A*W
    assert V[:4]==[0]*4
    assert W[:5]==[0]*5
    assert X[:6]==[0]*6
    assert S.expand(W[5]-A[5,4]*V[4])==0
    assert S.expand(X[6]-A[6,5]*W[5])==0
    Ac2=A*c.applyfunc(lambda u:u*u)
    assert S.expand(Ac2[6]-A[6,5]*c[5]**2-sum(A[6,j]*c[j]**2 for j in range(5)))==0
    Ac3=A*c.applyfunc(lambda u:u**3)
    assert S.expand(Ac3[6]-A[6,5]*c[5]**3-sum(A[6,j]*c[j]**3 for j in range(5)))==0
print('All full-vector chain and square-moment support identities pass.')
