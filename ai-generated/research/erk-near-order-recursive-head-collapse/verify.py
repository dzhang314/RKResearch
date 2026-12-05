#!/usr/bin/env python3
"""Exact rate and tree-moment checks for the recursive head-collapse criterion."""
from fractions import Fraction as F
from math import factorial as facn, prod
from random import Random
import sympy as S

data={8:F(59,21),9:F(23,7),10:F(559,141),11:F(211,47),12:F(577,111),13:F(157,27),14:F(6155,957)}
leaf=()
def ext(t,n=1):
    for _ in range(n):t=(t,)
    return t
def order(t):return 1+sum(map(order,t))
def fac(t):return order(t)*prod(map(fac,t))
def leaves(t,q):return t+(leaf,)*q
for p,gamma in data.items():
    m=p//2+1;L=p-m;a=2*m-p+1;s=(gamma-1)/2
    r=s;prev=None;rr=[r]
    for j in range(5,m+1):
        prev=r
        q=(3*s-j+4-max(F(0),p-j+1-(j-1)*r))/(j-1)
        r2=min(r,q)
        r=min(r,(3*s-j+4)/(j-1),r+(3*s-p+3)/(j-1))
        assert r==r2
        rr.append(r)
    assert gamma>=2 and a>=1 and L>=2 and a*r>=1 and a*prev>=2 and 3*s>=m-3
    assert gamma<F(8*p-15,15)
    print('p',p,'gamma',gamma,'m,L,a',m,L,a,'rates4..m',*map(str,rr),
          'tests',str(a*r),str(a*prev),str(3*s-(m-3)))
    # All order budgets and projected bush targets.
    for j in range(4,m+1):
        t=ext((leaf,)*(j-1),p-j)
        assert order(t)==p and F(facn(p),fac(t))==facn(j-1)
    W=ext(leaf,m);X=ext(W)
    assert order(W)==m+1 and order(X)==m+2
    for q in range(L):
        t=leaves(W,q)
        assert order(t)<=p and F(facn(m),fac(t))==F(1,m+1+q)
    for q in range(L-1):
        t=leaves(X,q)
        assert order(t)<=p and F(facn(m+1),fac(t))==F(1,m+2+q)
    Ac=ext((leaf,)*a)
    assert order(leaves(Ac,L-1))==m+2<=p
    assert p-a==2*L-1 and m-a==L-1
print('All exact rational rate inequalities, projected bush targets and order budgets pass.')

# Positive Hankel matrix and simple interior recovery polynomial for each tail.
z=S.symbols('z')
for p,gamma in data.items():
    m=p//2+1;L=p-m;a=2*m-p+1
    H=S.Matrix(L,L,lambda i,j:S.Rational(1,a+i+j+1))
    assert all(H[:k,:k].det()>0 for k in range(1,L+1))
    d=L-1
    G=S.Matrix(d,d,lambda i,j:S.Rational(1,a+i+j+2))
    rhs=S.Matrix([-S.Rational(1,a+d+i+2)for i in range(d)])
    c=G.inv()*rhs
    Q=S.Poly(z**d+sum(c[i]*z**i for i in range(d)),z)
    assert Q.count_roots(0,1)==d and S.discriminant(Q,z)!=0
    assert all(S.integrate(z**(a+1+k)*Q.as_expr(),(z,0,1))==0 for k in range(d))
    print('p',p,'Hankel det',H.det(),'recovery',Q.as_expr())
print('All target moment matrices and recovery polynomial root counts pass.')

# Terminal effective rows and chain-component products from exact full
# tableaux (arbitrary rational sample coefficients, not near-order examples).
rng=Random(92133)
for p in data:
    m=p//2+1;L=p-m;a=2*m-p+1
    A=[[F(0)]*p for _ in range(p)]
    for i in range(1,p):
        for j in range(i):
            A[i][j]=F(rng.choice([-3,-2,-1,1,2,3]),rng.choice([1,2,3,4]))
    b=[F(rng.choice([-3,-2,-1,1,2,3]),rng.choice([1,2,3,4]))for i in range(p)]
    mv=lambda v:[sum(x*y for x,y in zip(row,v))for row in A]
    left=lambda w:[sum(w[i]*A[i][j] for i in range(p))for j in range(p)]
    c=mv([1]*p);d=mv(c)
    chain=d[:]
    for _ in range(p-3):chain=mv(chain)
    chi=facn(p)*sum(x*y for x,y in zip(b,chain))
    assert chi
    beta=[facn(p)*x for x in b]
    rows={p:beta}
    for j in range(p-1,3,-1):
        beta=left(beta)
        assert beta[j:]==[0]*(p-j)
        assert beta[j-1]==facn(p)*b[-1]*prod(A[i][i-1]for i in range(j,p))
        rows[j]=beta
    B=rows[4][3]
    for j in range(4,m+1):
        assert B==rows[j][j-1]*prod(A[i][i-1]for i in range(4,j))
    prev=d[:]
    for _ in range(m-3):prev=mv(prev)
    W=mv(prev);X=mv(W)
    assert prev[:m-1]==[0]*(m-1) and W[:m]==[0]*m and X[:m+1]==[0]*(m+1)
    assert rows[m][m-1]*prev[m-1]==chi
    assert W[m]==A[m][m-1]*chi/rows[m][m-1]
    assert X[m+1]==A[m+1][m]*W[m]
    Ac=mv([t**a for t in c])
    assert Ac[m+1]==A[m+1][m]*c[m]**a+sum(A[m+1][i]*c[i]**a for i in range(m))
print('Exact rational full-tableau row/terminal/chain/Ac^a identities pass for every listed p.')
