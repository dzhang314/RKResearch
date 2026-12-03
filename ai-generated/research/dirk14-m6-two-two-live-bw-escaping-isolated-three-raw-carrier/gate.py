#!/usr/bin/env python3
"""Exact fixed self-primitive, signed three-raw moments and triangular controls."""
from fractions import Fraction as F
from itertools import product
import sys

assert sys.argv[1:] in ([],["fast"],["direct"])
direct = sys.argv[1:] == ["direct"]

def norm(a):
    a = list(map(F,a))
    while a and a[-1]==0:
        a.pop()
    return a

def scal(a,q): return norm(q*x for x in a)
def add(a,b): return norm((a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0)
                          for i in range(max(len(a),len(b))))
def neg(a): return scal(a,-1)
def mul(a,b):
    w=[F(0)]*max(0,len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            w[i+j]+=x*y
    return norm(w)
def divrem(a,b):
    a = norm(a)
    while len(a)>=len(b):
        term=[F(0)]*(len(a)-len(b))+[a[-1]/b[-1]]
        a=add(a,neg(mul(term,b)))
    return a
def derivative(a): return norm(i*a[i] for i in range(1,len(a)))
def xt(a): return [F(0)]+a
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def moment(b,a,k): return sum(bi*ai**k for bi,ai in zip(b,a))

D = norm([1,-27,225,-825,1485,-1287,429])
L = norm([-1,56,-756,4200,-11550,16632,-12012,3432])
if direct:
    # Reconstruct shifted Legendre polynomial independently.
    f0,f1 = [F(1)], [F(-1),F(2)]
    for n in range(1,7):
        f0,f1=f1,scal(add(scal(mul([-1,2],f1),2*n+1),scal(f0,-n)),F(1,n+1))
    assert L==f1
assert scal(derivative(L),F(1,56))==D
G=xt(D)
Gp=derivative(G)
assert add(derivative(mul([0,1,-1],derivative(L))),scal(L,56))==[]
if direct:
    from functools import reduce
    from fractions import Fraction
    # Integrate the x-coefficients of the divided difference independently.
    divided_x = [[F(0)]*(len(G)-k-2)+[G[-1]] for k in range(len(G)-1)]
    divided_x[-1]=[G[-1]]
    for k in reversed(range(len(G)-2)):
        divided_x[k]=add([G[k+1]],xt(divided_x[k+1]))
    J=[]
    for k,q in enumerate(divided_x):
        J=add(J,[F(0)]*(k+1)+scal(q,F(1,k+1)))
else:
    # For a monomial x^n, quotient sum integrates to H_n r^n.
    J=[F(0)]
    h=F(0)
    for n,z in enumerate(G[1:],1):
        h+=F(1,n)
        J.append(z*h)
L2=mul(L,L)
assert not divrem(add(scal(mul(L2,J),112),mul(add(L2,[-1]),Gp)),D)
print("Exact proper self-primitive: 112 L^2 J=(1-L^2)G' modulo the squarefree fixed D.")

n=0
for vs,eta,xi,zeta,shift in product([(F(1),F(2),F(3)),(F(1),F(-2),F(4)),(F(-3),F(5),F(2))],
                                      [F(1,8),F(3,5)], [F(-1,2),F(5,9)],
                                      [F(4,7),F(-2,5)], [F(0),F(3,7)]):
    p,q,r=vs
    e=[]
    for i,x in enumerate(vs):
        a=F(1)
        for j,y in enumerate(vs):
            if i!=j: a*=x-y
        e.append(1/a)
    b=[eta*p*q*r*ei/x for ei,x in zip(e,vs)]
    assert eta==sum(b) and moment(b,vs,1)==moment(b,vs,2)==0
    assert moment(b,vs,3)==eta*p*q*r and moment(e,vs,2)==1
    v=[x+shift for x in vs]
    if direct:
        assert moment(b,v,3)-eta*shift**3==eta*p*q*r
    else:
        assert moment(b,[x-shift for x in v],3)==eta*p*q*r
        assert moment(b,v,1)==eta*shift and moment(b,v,2)==eta*shift*shift

    chi=(xi-eta)/p
    a21=chi*q
    T=eta+chi*r-zeta
    s=(xi-zeta)*r
    if direct:
        a31=(s-q*T)/(p-q)
        a32=T-a31
    else:
        a32=(s-p*T)/(q-p)
        a31=T-a32
    A=[[xi,0,0],[a21,eta,0],[a31,a32,zeta]]
    assert [sum(row) for row in A]==[eta+chi*x for x in vs]
    assert [dot(row,vs) for row in A]==[xi*x for x in vs]
    assert [dot(e,col) for col in zip(*A)]==[zeta*q for q in e]
    assert sum(A[i][i] for i in range(3))-xi-zeta==eta
    n+=1
assert n==48
print(f"{n} exact signed three-carrier/actual middle-diagonal controls; nonzero pole factors kept.")
