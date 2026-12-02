#!/usr/bin/env python3
"""Exact Legendre/CD identities: coefficient mode and independent finite-polynomial identity grid."""
from fractions import Fraction as Q
from math import comb
from sys import argv

assert argv[1:] in ([],["direct"])
direct=argv[1:]==["direct"]

def leg(n):
    return tuple((-1)**(n-i)*comb(n,i)*comb(n+i,i) for i in range(n+1))
L=tuple(leg(n) for n in range(8))
def coeff(f,i): return f[i] if 0<=i<len(f) else 0
def scale(a,f): return tuple(a*x for x in f)
def plus(*polys):
    return tuple(sum(coeff(f,j) for f in polys) for j in range(max(map(len,polys))))
def mul(f,g):
    return tuple(sum(coeff(f,k)*coeff(g,j-k) for k in range(len(f)))
                 for j in range(len(f)+len(g)-1))
def at(f,x): return sum(a*x**j for j,a in enumerate(f))
D=(1,-27,225,-825,1485,-1287,429)
dp=tuple(j*L[7][j] for j in range(1,8))
assert dp==scale(56,D)

def remD(F):
    v=list(map(Q,F))
    for j in range(len(v)-1,5,-1):
        z=v[j]/D[-1]
        for i,g in enumerate(D):
            v[j-6+i]-=z*g
    return tuple(v[:6])

for i in range(8):
    for j in range(8):
        if direct:
            # Integrate the explicitly convolved product.
            s=sum(Q(t,k+1) for k,t in enumerate(mul(L[i],L[j])))
        else:
            s=sum(Q(x*y,a+b+1) for a,x in enumerate(L[i]) for b,y in enumerate(L[j]))
        assert s==(Q(1,2*i+1) if i==j else 0)

z=(-1,2)
g=plus(scale(6,L[5]),scale(-13,mul(z,L[6])),scale(7,L[7]))
h=plus(scale(7,L[6]),scale(-7,mul(z,L[7])),scale(-2,mul((0,1,-1),dp)))
theta_bracket=plus(scale(2,mul((0,-10,13),L[6])),
                   scale(-3,mul(z,plus(L[5],L[6]))),
                   mul((0,1,-1),dp))

def kernel(y): return plus(*(scale((2*j+1)*at(L[j],y),L[j]) for j in range(6)))

if direct:
    # Both degrees of the CD polynomial identity are at most six.
    for x in range(7):
        for y in range(7):
            k=sum((2*j+1)*at(L[j],x)*at(L[j],y) for j in range(6))
            assert (x-y)*k==3*(at(L[6],x)*at(L[5],y)-at(L[5],x)*at(L[6],y))
    # Degree at most eight, thus nine distinct points suffice.
    for y in range(9):
        assert at(g,y)==at(h,y)==at(theta_bracket,y)==0
        k=kernel(y)
        b=plus(scale(k[0],L[6]),scale(-1,k))
        want=mul((0,)+L[7],plus(scale(2*y*at(L[6],y),(-10,13)),
                                 scale(-3*(at(L[5],y)+at(L[6],y)),z)))
        assert not any(remD(plus(scale(y,mul((-y,1),b)),scale(-1,want))))
else:
    assert not any(g) and not any(h) and not any(theta_bracket)
    # Work symbolically in the parameter y, reducing each coefficient in x.
    K=tuple(plus(*(scale((2*j+1)*coeff(L[j],k),L[j]) for j in range(6)))
            for k in range(6))
    def kcol(k): return K[k] if 0<=k<len(K) else (0,)
    def bcol(k):
        kx=kcol(k)
        return plus(scale(kx[0],L[6]),scale(-1,kx))
    for j in range(7):
        cd=plus((0,)+kcol(j),scale(-1,kcol(j-1)),
                scale(-3*coeff(L[5],j),L[6]),scale(3*coeff(L[6],j),L[5]))
        assert not any(cd)
    for j in range(9):
        left=plus((0,)+bcol(j-1),scale(-1,bcol(j-2)))
        right=mul((0,)+L[7],
                  plus(scale(2*coeff(L[6],j-1),(-10,13)),
                       scale(-3*(coeff(L[5],j)+coeff(L[6],j)),z)))
        assert not any(remD(plus(left,scale(-1,right))))

print("64 exact Legendre orthogonality reads, shifted CD coefficient 3, derivative and recurrence, formal bracket and fixed-root reduction checked.")
