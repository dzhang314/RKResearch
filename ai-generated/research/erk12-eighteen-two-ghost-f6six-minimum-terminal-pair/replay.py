#!/usr/bin/env python3
"""ERK12 terminal-pair zero-eliminant exit: exact QQ and split-prime gates."""
from itertools import permutations
from math import prod

import sympy as s

x, y, z = s.symbols('x y z')
J = lambda n: s.Poly(s.jacobi(n, 0, 1, 2*z-1), z).monic().as_expr()
J5, J6 = J(5), J(6)
j5, j6 = J5.subs(z, x), J6.subs(z, x)
assert j5 == x**5-30*x**4/11+30*x**3/11-40*x**2/33+5*x/22-s.Rational(1,77)
assert j6 == x**6-42*x**5/13+105*x**4/26-350*x**3/143+105*x**2/143-14*x/143+s.Rational(7,1716)
assert s.Poly(s.gcd(j5, j6), x).degree() == 0
N = j5*J6-j6*J5
D, zero = s.div(N, z-x, z)
assert zero == 0
D = D.expand()
Dy = D.subs(z, y)
W, zero = s.div(D-Dy, z-y, z)
assert zero == 0
W = W.expand()

def primitive_at(poly, a):
    return sum(coef*a**(power+1)/(power+1)
               for (power,), coef in s.Poly(poly, z).terms()).expand()

def primitive_integer(poly):
    return s.Poly(poly, x, y).clear_denoms()[1].primitive()[1].as_expr()

G = z*(z-x)*W
A = primitive_integer(s.cancel(primitive_at(z*W, x)/x**2))
B = primitive_integer(s.cancel((primitive_at(G, y)*x*j5
                              - primitive_at(G, x)*y*J5.subs(z, y))/(x*y*(y-x))))
D = primitive_integer(Dy)
assert tuple((s.degree(f,x),s.degree(f,y)) for f in (D,A,B)) == ((5,5),(9,4),(10,8))
R = s.Poly(s.resultant(D,A,y),x,domain=s.QQ)
S = s.Poly(s.resultant(D,B,y),x,domain=s.QQ)
assert (R.degree(),S.degree()) == (65,90)
common = s.Poly(j5**5,x,domain=s.QQ)
assert s.gcd(R,S).monic() == common
# An independent degree-preserving mod 101 check against the exact QQ quotient.
def reduced(pol, p):
    return s.Poly(pol.clear_denoms()[1].as_expr(), x, modulus=p)
U,V = (R.exquo(common),S.exquo(common))
U,V = reduced(U,101),reduced(V,101)
assert (U.degree(),V.degree()) == (40,65)
assert s.gcd(U,V).degree() == 0
print('pencil: QQ degrees (65, 90), exact monic gcd J5^5; mod101 quotient degrees (40, 65), gcd 1')

p=2267
roots=(412,790,1234,1300,1419)
assert reduced(s.Poly(j5,x,domain=s.QQ),p).monic() == s.Poly(prod(x-r for r in roots),x,modulus=p)
assert len(set(roots)) == 5 and all(roots)
fixed=[]
for a,b in permutations(roots,2):
    f=s.Poly(prod(z-r for r in roots if r not in (a,b)),z,modulus=p)
    fixed.append(sum(int(v)*pow(a,k+2,p)*pow(k+2,-1,p) for (k,),v in f.terms()) % p)
assert len(fixed)==20 and all(fixed) and prod(fixed)%p==809
print('fixed: all 20 split-prime first primitives nonzero, product 809 mod 2267')

if '--lean-data' in __import__('sys').argv:
    for name,poly in [('quotA',U),('quotB',V)]:
        print('def '+name+' : List Int := '+str([int(a)%101 for a in poly.monic().all_coeffs()[::-1]]))
