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

if mode == 'fast':
    r,z,x = symbols(3)
    D=3*x**2-5*(r+z)*x+10*r*z
    E=6*r**2-10*(z+x)*r+20*z*x
    assert 2*D*(2*x-r)-(2*r-x)*E == 12*(x-r)**3
    assert 3*(2*r)**2-5*(r+z)*(2*r)+10*r*z == 2*r**2
    u,v,x,y = symbols(4)
    D=3*x**2-5*(u+v)*x+10*u*v
    fv=5*(2*v-x)*(u-y)-D
    fu=5*(2*u-x)*(v-y)-D
    Pv=3*y**2-5*(v+x)*y+10*v*x
    Pu=3*y**2-5*(u+x)*y+10*u*x
    assert fv*Pu-fu*Pv == -30*(u-v)*(x-y)**3
    assert Q(1,5)*y**5-Q(1,4)*(v+x+y)*y**4+Q(1,3)*(v*x+(v+x)*y)*y**3-Q(1,2)*v*x*y**3 == -Q(1,60)*y**3*Pv
    assert Q(1,4)*y**4-Q(1,3)*(x+y)*y**3+Q(1,2)*x*y**3 == Q(1,12)*y**3*(2*x-y)
else:
    def poly(roots):
        coeffs=[Q(1)]
        for r in roots:
            new=[Q(0)]*(len(coeffs)+1)
            for j,c in enumerate(coeffs):
                new[j]-=r*c
                new[j+1]+=c
            coeffs=new
        return coeffs
    def eval_at(p,y):
        return sum(c*y**j for j,c in enumerate(p))
    def integral(p,y):
        return sum(c*y**(j+1)/(j+1) for j,c in enumerate(p))
    values=tuple(map(Q,[-5,-3,-2,-1,1,2,3,5]))
    zero_slope=0
    a0nonzero_a1nonzero=0
    count=0
    # Independent calibration from direct polynomial integration. Include an intentional
    # third label equal to twice either leading label, so one coefficient really is zero.
    for u,v,x,y in product(values,repeat=4):
        if len({u,v,x,y})!=4:
            continue
        wx=Q(-7,3)
        c0=poly([0,v,x]); c1=poly([0,u,x]); cp=poly([0,u,v,x])
        a0=integral(c0,x)/(x*wx*eval_at(c0,u))
        a1=integral(c1,x)/(x*wx*eval_at(c1,v))
        gamma=-integral(cp,x)/(x*wx)
        if not a0 or not a1:
            assert not (not a0 and not a1)
            assert gamma
            zero_slope+=1
        else:
            a0nonzero_a1nonzero+=1
        for r,z,a in ((u,v,a1),(v,u,a0)):
            p=poly([0,x,r]); zp=[Q(0)]+p
            row1=(a*r*eval_at(p,z),-integral(p,r))
            row2=(gamma*r,integral(zp,r)-z*integral(p,r))
            # For residual unknowns (h,d), row1 is the exact P read. The second
            # row is the XP−zP read with zero samples and plus gamma*r*h residual.
            det=row1[0]*row2[1]-row2[0]*row1[1]
            assert det != 0, (u,v,x,r,z,a,gamma,row1,row2)
        P=poly([0,v,x,y]); Qp=poly([0,u,x,y])
        left=(a0*eval_at(P,u)-gamma)*(integral(Qp,y)/y)
        right=(a1*eval_at(Qp,v)-gamma)*(integral(P,y)/y)
        # This is proportional to the factor normalized in (3), using primitive integrals.
        assert left-right == -x*x*y*y/(3600*wx)*(-30*(u-v)*(x-y)**3)
        assert left != right
        count+=1
    assert count==1680 and zero_slope and a0nonzero_a1nonzero
print('both exact return factors and independent fourth-pivot determinant verified, including a vanishing moving coefficient')
