#!/usr/bin/env python3
"""Exact preconditions for a new regular scalar ninth, independent from old orientation."""
from itertools import permutations
from headpoly import ev,mp,inv,hull
def det(A):
    n=len(A)
    d=0
    for p in permutations(range(n)):
        s=(-1)**sum(p[i]>p[j]for i in range(n)for j in range(i+1,n))
        t=s
        for i,j in enumerate(p):t=t*A[i][j]
        d=d+t
    return d
def jet(z):
    return [z,-z*(4*z-1)/(z+2),z*(4*z-1)*(z*z+11*z-3)/((z+2)*(4*z+5)),
            -z*(4*z-1)*(7*z**3+23*z*z-14*z+2)/((z+1)*(z+2)*(4*z+5))]
def eve(z,y):
    L=jet(z);Ri=inv([1,-1,*L],5)
    t=(1-z)/(2*z+1);la=-(2*z+1)*(4*z-1)/((z-1)*(8*z+1))
    return L,Ri,t,la
def gates(z,y):
    L,Ri,t,la=eve(z,y)
    out=[]
    for k in range(5):
        m=[-L[k-1-i]for i in range(k)]+[y**0,-y**0]
        I=[0,*[a/(i+2)for i,a in enumerate(m)]]
        C=sum(a*Ri[i]*y**(j-i-1)for j,a in enumerate(I)for i in range(j))
        K=t**k+la*ev(m,t)
        out.append((ev(m,y),ev(I,y),C,y**k,K))
    return out
def scalar(z,eta,X,cf):
    coeff=cf(z,eta)
    ratio=(2*z+1)/(8*z+1)
    y=X/eta
    L,Ri,t,la=eve(z,y)
    J=sum(c*sum(X**h/(j+1-h)for h in range(j+1))for j,c in enumerate(coeff))
    lam=la-eta*ratio*(y-t)*J
    G=gates(z,y)
    A=[[lam*m+u,K,-L[i],lam*I-C]for i,(m,I,C,u,K) in enumerate(G[:4])]
    return [ev(coeff,1),ev(coeff,X),10**8*det(A)],(y,t,lam,coeff,G,L)
def ell4(Phi,z):
    R=[1,-1,*jet(z)]
    M=mp(Phi[::-1],inv(R,5))[:6]
    return Phi[0]-sum(M[i]*R[6-i]for i in range(1,6))
def arm6(u,z,target,n):
    F=hull([n(1),n("1/2"),u,n("3/5"),n("-6/5")])
    a=ell4([0,*F],z)
    b=ell4(mp(F,[n(-1),n(1)]),z)-a
    return (target-a)/b
