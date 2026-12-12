#!/usr/bin/env python3
"""Sparse-v determinant for the repeated proper ordinary clock."""
from itertools import combinations
from math import comb, isqrt, prod
import sys


def leg(n):
    return [(-1)**(n+j)*comb(n,j)*comb(n+j,j) for j in range(n+1)]


def jac(n):
    a,b=leg(n),leg(n+1)
    c=[u+v for u,v in zip(a+[0],b)]
    assert c[0]==0 and all(not u%2 for u in c)
    return [u//2 for u in c[1:]]


def forms(x,y,z):
    s,p=y+z,y*z
    A=3*p*x-2*p-5*s*x*x+4*s*x+7*x**3-6*x*x
    H=(x**3*(7*p**2*s+133*p**2-49*p*s**2+14*p*s-63*p+7*s**3+7*s**2)
       +x*x*(17*p**3-8*p**2*s*s-137*p**2*s+18*p**2+41*p*s**3+18*p*s*s-17*p*s+57*p-8*s**4+s**3-8*s*s)
       +x*(2*p**3*s+41*p**3-12*p**2*s*s+39*p**2*s-27*p**2-12*p*s**3+9*p*s*s-18*p*s+2*s**4+2*s**3)
       -p**3*s-16*p**3+6*p**2*s*s-p**2*s+8*p**2-p*s**3-p*s*s)
    return A,H


def denom(x,y,z):
    return x**4*y*z*(x-1)**8*(x-y)**2*(x-z)**2*(y-1)**3*(y-z)*(z-1)**3


def det(rows):
    a,b,c=rows
    return sum(a[i]*(b[j]*c[k]-b[k]*c[j]) for i,j,k in ((0,1,2),(1,2,0),(2,0,1)))


def coefficients(xs,inv):
    L=[inv(x)+sum(inv(x-y) for y in xs if x!=y) for x in xs]
    u=[inv(1-x) for x in xs]
    q=1+sum(u)
    A=[r*r-2*l*r for r,l in zip(u,L)]
    B=[-2*r**3+2*l*r*r for r,l in zip(u,L)]
    F=2*q*A[0]+B[0]
    N=[A[0]*b-B[0]*a for a,b in zip(A,B)]
    E=[n*(1-x) for n,x in zip(N,xs)]
    T=[F*r*(A[0]*r+B[0])-A[0]*n for r,n in zip(u,N)]
    return L,E,T


def symbolic(direct):
    import sympy as sy
    x,y,z=sy.symbols("x y z")
    rows=[[sy.factor(u) for u in r] for r in coefficients((x,y,z),lambda a:1/a)]
    a,h=forms(x,y,z)
    if direct:
        P=lambda f:sy.Poly(f,x,y,z,domain=sy.QQ)
        cleared=[]
        common=[]
        for r in rows:
            nd=[tuple(map(P,sy.fraction(f))) for f in r]
            C=prod(d for n,d in nd)
            common.append(C)
            cleared.append([n*C.exquo(d) for n,d in nd])
        assert (det(cleared)*P(denom(x,y,z))+12*P(a)**2*P(h)*prod(common)).is_zero
    else:
        L,E,T=rows
        actual=sy.factor(L[0]*(E[1]*T[2]-E[2]*T[1])+T[0]*(L[1]*E[2]-L[2]*E[1]))
        assert sy.cancel(actual*denom(x,y,z)+12*a*a*h)==0
    print("Exact rational identity for the sparse-v 3 by 3 determinant.")

def verify(p,theta,label,direct):
    assert p>13 and all(p%i for i in range(2,isqrt(p)+1))
    inv=lambda x:pow(x%p,-1,p)
    def val(f,x):
        s=0
        for a in reversed(f):
            s=(s*x+a)%p
        return s
    hull=[(a+theta*b)%p for a,b in zip(jac(7),jac(6)+[0])]
    roots=[r for r in range(1,p) if not val(hull,r)]
    assert len(roots)==7 and hull[0] and hull[-1]
    if label=="Gauss degeneration":
        assert [a*inv(hull[-1])%p for a in hull]==[a*inv(leg(7)[-1])%p for a in leg(7)]
    else:
        assert 1 in roots
    aggregate=1
    count=0
    for tau in roots:
        for y,z in combinations([r for r in roots if r!=tau],2):
            for e in roots:
                if e in (tau,y,z):
                    continue
                xs=tuple(r*inv(e)%p for r in (tau,y,z))
                a,h=forms(*xs)
                assert a%p and h%p,(p,tau,y,z,e)
                if direct:
                    d=det(coefficients(xs,inv))%p
                    assert d and (d*denom(*xs)+12*a*a*h)%p==0
                aggregate=aggregate*a*h*pow(e,11,p)%p
                count+=1
    assert count==420
    print(f"{p}: {label}; {count} nonzero homogeneous role products; product {aggregate}.")


if __name__=="__main__":
    assert sys.argv[1:] in ([],["direct"])
    direct=bool(sys.argv[1:])
    symbolic(direct)
    for p in (3877,6709):
        verify(p,7*pow(8,-1,p)%p,"Gauss degeneration",direct)
    for p in (3203,4253):
        verify(p,-1,"Lobatto",direct)
