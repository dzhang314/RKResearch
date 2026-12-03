#!/usr/bin/env python3
from fractions import Fraction as Q
import sys

class Poly:
    def __init__(self, v=0):
        self.d = {k:Q(a) for k,a in (v if isinstance(v,dict) else {(0,0):v}).items() if a}
    @staticmethod
    def cast(v): return v if isinstance(v,Poly) else Poly(v)
    def __add__(self,v):
        u = self.d.copy()
        for k,a in self.cast(v).d.items(): u[k] = u.get(k,0)+a
        return Poly(u)
    __radd__=__add__
    def __neg__(self): return Poly({k:-a for k,a in self.d.items()})
    def __sub__(self,v): return self+-self.cast(v)
    def __rsub__(self,v): return self.cast(v)+-self
    def __mul__(self,v):
        u = {}
        for (i,j),a in self.d.items():
            for (k,l),b in self.cast(v).d.items():
                key=i+k,j+l
                u[key]=u.get(key,0)+a*b
        return Poly(u)
    __rmul__=__mul__
    def __pow__(self,n):
        a=Poly(1)
        for _ in range(n): a=a*self
        return a
    def at(self,z):
        z=self.cast(z)
        return sum((a*Poly({(i,0):1})*z**j for (i,j),a in self.d.items()),Poly())
    def above(self,n,z_num,z_den):
        assert all(j<=n for i,j in self.d)
        return sum((a*Poly({(i,0):1})*z_num**j*z_den**(n-j)
                    for (i,j),a in self.d.items()),Poly())
    def I(self): return Poly({(i,j+1):a/(j+1) for (i,j),a in self.d.items()})

def sparse():
    x,z=Poly({(1,0):1}),Poly({(0,1):1})
    raw=z*(z-1)*(z-x)
    p,j=raw.I(),(z*raw).I()
    q=x*x-4*x+1
    yn=-x*(x+1)
    down=5*(x-2)*(2*x-1)
    up=6*(1-x)**2*z-x*(1+x)
    expected=-z*z*(x-z)*(z-1)*(q*z+x*(x+1))
    assert not (2*(down*j-up*p)-expected).d
    expected_y=x**3*(x-2)*(x+1)**2*(5*x*x-14*x+5)
    assert not (p.above(4,yn,q)-p.at(1)*expected_y).d
    assert not (12*p.at(1)-(2*x-1)).d and not (60*j.at(1)-(5*x-3)).d
    assert not (12*p.at(x)-x**3*(2-x)).d
    assert not (60*j.at(x)-x**4*(5-3*x)).d
    expected1=3*(x-2)*(5*x**3-6*x*x+4*x-1)
    expected2=3*x*(2*x-1)*(x**3-4*x*x+6*x-5)
    expected3=3*x*(x+1)*(x*x-3*x+1)
    assert not (q*up.at(1)-down*yn-expected1).d
    assert not (q*up.at(x)-down*yn-expected2).d
    assert not (up.above(1,yn,q)-down*yn-expected3).d
    # Subtract 5 times the golden quadratic; possible shared root x=0 is not golden.
    assert not (5*x*x-14*x+5-5*(x*x-3*x+1)-x).d

def direct():
    # Independent cubature from the first three moments and finite exact uniqueness.
    # In (4) the cleared degree in x is <=3, degree in z <=5.
    def F(x,z,n):
        z=Q(z)
        return z**(n+4)/(n+4) - (x+1)*z**(n+3)/(n+3)+x*z**(n+2)/(n+2)
    for x in map(Q,(-5,-3,0,3,4,7)):
        for z in map(Q,(-5,-3,-1,0,1,2,4,7)):
            q=x*x-4*x+1
            left = (10*(x-2)*(2*x-1)*F(x,z,1)
                    -2*(6*(1-x)**2*z-x*(x+1))*F(x,z,0))
            right = -z*z*(x-z)*(z-1)*(q*z+x*(x+1))
            assert left==right
    # Degree at most 9 after clearing the fourth power of q.
    # The third-position affine factors have degree at most 5 after clearing.
    for x in map(Q,range(3,16)):
        q=x*x-4*x+1
        y=-x*(x+1)/q
        assert q**4*F(x,y,0)==F(x,1,0)*x**3*(x-2)*(x+1)**2*(5*x*x-14*x+5)
        assert F(x,1,0)==(2*x-1)/12 and F(x,1,1)==(5*x-3)/60
        assert F(x,x,0)==x**3*(2-x)/12 and F(x,x,1)==x**4*(5-3*x)/60
        phi = lambda z:(6*(1-x)**2*z-x*(x+1))/(5*(x-2)*(2*x-1))
        assert phi(1)-y == 3*(5*x**3-6*x*x+4*x-1)/(5*(2*x-1)*q)
        assert phi(x)-y == 3*x*(x**3-4*x*x+6*x-5)/(5*(x-2)*q)
        assert phi(y)-y == 3*x*(x+1)*(x*x-3*x+1)/(5*(x-2)*(2*x-1)*q)
        assert (5*x*x-14*x+5)-5*(x*x-3*x+1)==x

(direct if sys.argv[1]=='direct' else sparse)()
print('Third pure commutator: exact cubic relation, signed third ratio and zero-amplitude guard.')
print('Rank-two early carrier: exact first/second cubic and third quadratic factors, with fourth pure diagonal.')
