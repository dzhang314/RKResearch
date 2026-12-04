#!/usr/bin/env python3
from fractions import Fraction as Q
from itertools import product
from math import prod
import sys

mode = sys.argv[1]

class Polynomial:
    def __init__(self, terms):
        self.terms = {key: value for key, value in terms.items() if value}

    def __add__(self, rhs):
        terms = dict(self.terms)
        for key, value in rhs.terms.items():
            terms[key] = terms.get(key, 0) + value
        return Polynomial(terms)

    def __sub__(self, rhs):
        return self + (-1) * rhs

    def __mul__(self, rhs):
        terms = {}
        for left, a in self.terms.items():
            for right, b in rhs.terms.items():
                key = tuple(x + y for x, y in zip(left, right))
                terms[key] = terms.get(key, 0) + a * b
        return Polynomial(terms)

    def __rmul__(self, scalar):
        return Polynomial({key: scalar * value for key, value in self.terms.items()})

    def __pow__(self, exponent):
        acc = Polynomial({(0,) * len(next(iter(self.terms))): 1})
        for _ in range(exponent):
            acc *= self
        return acc

    def __eq__(self, rhs):
        return self.terms == rhs.terms if isinstance(rhs, Polynomial) else rhs == 0 and not self.terms


def symbols(n):
    return [Polynomial({tuple(int(i == j) for j in range(n)): 1}) for i in range(n)]

one=Polynomial({(0,)*3:1})
class Rational:
    def __init__(self,n,d=one):
        self.n,self.d=n,d
    def obj(self,z):
        return z if isinstance(z,Rational) else Rational(z*one)
    def __add__(self,z):
        z=self.obj(z); return Rational(self.n*z.d+z.n*self.d,self.d*z.d)
    __radd__=__add__
    def __mul__(self,z):
        z=self.obj(z); return Rational(self.n*z.n,self.d*z.d)
    __rmul__=__mul__
    def __neg__(self): return (-1)*self
    def __sub__(self,z): return self+(-self.obj(z))
    def __rsub__(self,z): return self.obj(z)+(-self)
    def __truediv__(self,z):
        z=self.obj(z)
        assert z.n!=0
        return Rational(self.n*z.d,self.d*z.n)
    def __pow__(self,k):
        return Rational(self.n**k,self.d**k)
    def __eq__(self,z):
        z=self.obj(z)
        return self.n*z.d==self.d*z.n

def finish(u,v,x,Wv,G,Wu,Wx,JP,case):
    j2,j3,j4=JP(u,v,v)
    kv=-j2/(Wv*u*v)
    dv=(u+v)*G-j4/Wv
    if case=='early':
        j2,j3,j4=JP(u,v,u)
        assert G*Wu==-j3
        ku=-j2/(Wu*u*v)
        du=(u+v)*G-j4/Wu
        ks=(ku-kv)/(u-v)
        ds=(du-dv)/(u-v)
        assert ks==-3*(u-v)**3/(u*v**2*(u-2*v))
        assert ds==3*u*(u-v)**3/(5*(u-2*v))
        assert -ds/ks==v**2*u**2/5
    else:
        j2,j3,j4=JP(v,x,x)
        tap=(u-v)*(u-x)
        assert Wx*(u*tap-G)==j3
        kx=(tap-j2/Wx)/(v*x)
        dx=u*u*tap+(v+x)*G-j4/Wx
        ks=(kx-kv)/(x-v)
        ds=(dx-dv)/(x-v)
        assert ks==-3*u*(u-v)*(x-v)**2/(v**2*x**2*(x-2*v))
        assert ds==3*u*(u-v)*(x-v)**2/(5*(x-2*v))
        assert -ds/ks==v**2*x**2/5

if mode=='fast':
    u,v,x=map(Rational,symbols(3))
    Wv=-v**3/(6*u*(u-v)); G=u*(u-v)*(u-v/2)
    Wu=u**2*(u-2*v)/(6*(u-v)*(2*u-v))
    Wx=x**3*(2*v-x)/(6*u*(u-v)*(v-2*x))
    def JP(a,b,y):
        return tuple(y**(j+3)/(j+3)-(a+b)*y**(j+2)/(j+2)+a*b*y**(j+1)/(j+1) for j in range(3))
    finish(u,v,x,Wv,G,Wu,Wx,JP,'early')
    finish(u,v,x,Wv,G,Wu,Wx,JP,'late')
else:
    def JP(a,b,y):
        coeffs=[a*b,-(a+b),Q(1)]
        return tuple(sum(z*y**(i+j+1)/(i+j+1) for i,z in enumerate(coeffs)) for j in range(3))
    zeros=set()
    total=0
    for u,v,x in product(map(Q,[-5,-4,-2,-1,1,2,4,5]),repeat=3):
        if len({u,v,x})!=3:
            continue
        Wv=-v**3/(6*u*(u-v))
        G=-JP(u,v,v)[1]/Wv
        assert G==u*(u-v)*(u-v/2)
        if G and JP(u,v,u)[1]:
            Wu=-JP(u,v,u)[1]/G
            finish(u,v,x,Wv,G,Wu,None,JP,'early')
            total+=1
        else:
            zeros.add('early')
            if not G: assert JP(u,v,u)[1]
            else: assert JP(u,v,u)[0]
        denom=u*(u-v)*(u-x)-G
        if denom and JP(v,x,x)[1]:
            Wx=JP(v,x,x)[1]/denom
            finish(u,v,x,Wv,G,None,Wx,JP,'late')
            total+=1
        else:
            zeros.add('late')
            if not denom: assert JP(v,x,x)[1]
            else: assert JP(v,x,x)[0]
    assert total>400 and zeros=={'early','late'}
print('both exact mixed-direction slopes, all exceptional divisions, and the positive square ratio checked')
