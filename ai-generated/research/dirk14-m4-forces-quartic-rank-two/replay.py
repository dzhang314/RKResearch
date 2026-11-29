#!/usr/bin/env python3
from itertools import permutations
from math import prod
import sympy as S

x=S.symbols("x")
D=1-27*x+225*x**2-825*x**3+1485*x**4-1287*x**5+429*x**6
L5,L6,L7=[S.legendre(k,2*x-1).expand() for k in (5,6,7)]
H8=(L6+L7).expand()
H9=(L5+L6).expand()
J=lambda f,z:S.integrate(f,(x,0,z))
assert S.expand(S.diff(L7,x)-56*D)==0
assert D.subs(x,0)==D.subs(x,1)==1
assert S.Poly(D,x).count_roots(0,1)==6
assert all(J(x*(1-x)*D*x**j,1)==0 for j in range(6))
assert all(J(H8*x**j,1)==0 for j in range(6))
assert all(J(H9*x**j,1)==0 for j in range(5))
assert H8.subs(x,0)==H9.subs(x,0)==0
assert H8.subs(x,1)==2
A=-20020*x**5+50050*x**4-45276*x**3+17864*x**2-2888*x+135
B=160160*x**6-480480*x**5+543928*x**4-287056*x**3+70116*x*x-6668*x+140
assert S.expand(A*L7+B*D-5)==0
assert S.expand(H8-2*x*L7-16*x*(1-x)*D)==0
assert S.expand(3*H9-(13*x-10)*H8-104*x*(1-x)*D)==0

p=1361
assert S.isprime(p)
assert 429 % p
dc=list(map(int,S.Poly(D,x).all_coeffs()[::-1]))
hc=list(map(int,S.Poly(H8,x).all_coeffs()[::-1]))

def evaluate(c,z):
    return sum(v*pow(z,j,p) for j,v in enumerate(c))%p

def primitive(f,i,z):
    return sum(v*pow(z,i+j+1,p)*pow(i+j+1,-1,p)
               for j,v in enumerate(f))%p

def determinant(matrix):
    a=[r[:] for r in matrix]
    det=1
    for i in range(len(a)):
        j=next((j for j in range(i,len(a)) if a[j][i]%p),None)
        if j is None:
            return 0
        if j!=i:
            a[i],a[j]=a[j],a[i]
            det=-det
        pivot=a[i][i]%p
        det=det*pivot%p
        pinv=pow(pivot,-1,p)
        for j in range(i+1,len(a)):
            t=a[j][i]*pinv%p
            for k in range(i,len(a)):
                a[j][k]=(a[j][k]-t*a[i][k])%p
    return det%p

roots=[z for z in range(p) if evaluate(dc,z)==0]
assert roots==[228,425,610,752,937,1134]
values=[]
for a,b in permutations(roots,2):
    for t in roots+[1]:
        if t==a or t==b:
            continue
        rows=[([0,1],a,0),([0,0,1],a,0),([0,0,0,1],a,evaluate(hc,a)),
              ([0,-a,1],b,0),([0,0,-a,1],b,evaluate(hc,b)),
              ([0,a*b,-a-b,1],t,evaluate(hc,t))]
        det=determinant([[primitive(f,j,z) for j in range(5)]+[leak]
                         for f,z,leak in rows])
        assert det, (a,b,t)
        values.append(det)
assert len(values)==150
assert prod(values)%p==941
print("exact D and the two leakage profiles, primitive degree and Bezout identities passed")
print("prime 1361: 150 ordered clean triples, determinant product 941")
