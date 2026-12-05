#!/usr/bin/env python3
"""Exact verification of new tall-clock identity and general linear obstruction constants."""
from fractions import Fraction as F
from math import factorial
import sympy as S
p,m,k,x=S.symbols("p m k x")
Q0=(m-1)*(m-2)-p*(m-2)*(k+x)+p*(p-1)*k*x
J0=m-2-p*k; L0=m-1-p*x
assert S.expand(J0*L0-Q0-p*k*(x-1))==0

def order(t):return 1+sum(map(order,t))
def fac(t):
    ans=order(t)
    for u in t:ans*=fac(u)
    return ans
def ext(t,n):
    for _ in range(n):t=(t,)
    return t
def ew(p,m,t):
    n=order(t)
    assert n<=m
    return F(factorial(p)*factorial(n),factorial(n+p-m)*fac(t))
for p0 in range(5,21):
    for m0 in range(4,p0+1):
        e=ext((),m0-3)
        tests=[(e,p0*(p0-1)),(ext(e,1),p0),(ext(e,2),1),
            (e+((),),(m0-2)*p0),(e+((),()) ,(m0-1)*(m0-2)),
            (ext(e+((),),1),m0-2),(ext(e,1)+((),),m0-1)]
        assert all(ew(p0,m0,t)==w for t,w in tests)
print("All exact effective tall-tree moment targets and target product polynomial pass, p<=20.")

def support_test(A,b,m0):
    n=A.rows
    assert all(b[j]==0 for j in range(m0,n))
    c=A*S.ones(n,1); C=S.diag(*c)
    e=A**(m0-3)*S.ones(n,1)
    k0=c[m0-3];w0=c[m0-2];x0=c[m0-1]
    I=S.eye(n)
    P=(b*A*A*e)[0]
    Q=(b*(C-k0*I)*(C-x0*I)*e)[0]
    J=(b*A*(C-k0*I)*e)[0]
    L=(b*(C-x0*I)*A*e)[0]
    exprs=[(P,b[m0-1]*A[m0-1,m0-2]*A[m0-2,m0-3]*e[m0-3]),
      (Q,b[m0-2]*(w0-k0)*(w0-x0)*e[m0-2]),
      (J,b[m0-1]*A[m0-1,m0-2]*(w0-k0)*e[m0-2]),
      (L,b[m0-2]*(w0-x0)*A[m0-2,m0-3]*e[m0-3])]
    assert all(S.expand(a-b)==0 for a,b in exprs)
    assert S.expand(P*Q-J*L)==0
for n in range(4,8):
    A=S.zeros(n)
    for i in range(n):
        for j in range(i):A[i,j]=S.Symbol(f'a{i+1}{j+1}')
    for m0 in range(4,n+1):
        b=S.Matrix([[S.Symbol(f'b{i+1}') if i<m0 else 0 for i in range(n)]])
        support_test(A,b,m0)
print("Symbolic support factorization PQ=JL verified for all 4<=m<=n<=7 (no divisions).")

for p0 in range(6,21):
    A=S.zeros(p0)
    for i in range(p0):
        for j in range(i):A[i,j]=i+j+2
    b=S.Matrix([[i+1 for i in range(p0)]])
    for m0 in range(4,p0+1): support_test(A,b*A**(p0-m0),m0)
print("Independent exact rational effective-row support replay passes for p<=20.")

t=S.Symbol("t")
for p0 in range(6,21):
    J2=F(2*factorial(p0-4),factorial(p0-1))
    J3=F(6*factorial(p0-4),factorial(p0))
    assert J3/J2==F(3,p0)
    assert S.integrate(t**2*(t-1)**(p0-4),(t,0,1))==(-1)**(p0-4)*J2
    assert S.integrate(t**3*(t-1)**(p0-4),(t,0,1))==(-1)**(p0-4)*J3
    c=list(map(S.Integer,range(p0))) # arbitrary distinct nodes; mask accounting
    b=[S.Integer(i+2)for i in range(p0)]
    u,v,k0,w0=c[1:5]
    f=t*(t-u)*(t-v)
    D=S.prod(t-cj for cj in c[5:])
    N4=sum(bi*(f*(t-w0)*D).subs(t,ci)for bi,ci in zip(b,c))
    N5=sum(bi*(f*(t-k0)*D).subs(t,ci)for bi,ci in zip(b,c))
    assert N4==b[3]*(f*(t-w0)*D).subs(t,k0)
    assert N5==b[4]*(f*(t-k0)*D).subs(t,w0)
    assert N4-N5==(k0-w0)*sum(bi*(f*D).subs(t,ci)for bi,ci in zip(b,c))
    r=p0-5
    assert r>=1 and p0-4>=2 and p0-6>=0
    # Exponent bookkeeping in the v/tau estimate:
    assert F(1,r)+F(r-1,r)==1
    assert -F(r-1,r)==F(1,r)-1
print("All stage-four/five mask identities, exact beta integrals and power relations pass, p=6..20.")
