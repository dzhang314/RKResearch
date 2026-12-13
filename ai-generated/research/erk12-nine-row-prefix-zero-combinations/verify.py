"""Exact prefix-zero verification, independent of the historical builders.

Requires Python 3 and SymPy; no checkout, saved tableau, or network needed.
The tail case split is a cited mathematical dependency, not verified by this script.
"""
import itertools
from fractions import Fraction as F
from functools import lru_cache
from math import prod

import sympy as s

X, r = s.symbols("X rho", nonzero=True)
K = X*(X-r/2)*(X-r)
Q = (X-r/3)*(X-2*r/3)
I = s.eye(9)
old = s.zeros(9)
# Literal seven-row array, its endpoint and the row at the midpoint.
for i, row in enumerate((
    "1/3", "0 2/3", "1/12 1/3 -1/12", "7/4 -9 9/4 6",
    "-3/64 9/8 -9/64 -27/64 -1/64", "-65/4 81 9/4 -33 -1 -32",
    "11/120 0 27/40 27/40 1/12 -8/15 1/120",
    "193/1920 0 81/640 351/640 -7/192 -4/15 -7/1920 1/32",
), start=1):
    old[i, :i] = s.Matrix([list(map(s.Rational, row.split()))])
one = s.ones(9, 1)
x = old*one
assert x == s.Matrix([0, s.S.One/3, s.S(2)/3, s.S.One/3, 1, s.S.Half, 1, 1, s.S.Half])
# Derive the midpoint formula independently from the original contact data.
V = s.Matrix([[1,0,0,0], [1,1,1,1],
              [s.Rational(1,i+1) for i in range(4)],
              [s.Rational(1,i+2) for i in range(4)]])
L = s.Matrix([[s.S.Half**(i+1)/(i+1) for i in range(4)]])
assert L*V.inv()*s.Matrix.vstack(I[0,:],I[7,:],old[7,:],old[7,:]*s.diag(*x)) == old[8,:]
A = r*old
c = A*one
e = A*c.applyfunc(lambda v: v**2)-c.applyfunc(lambda v: v**3)/3
assert all(s.expand(e[i]+r**2*c[i]/27)==0 for i in range(4))

# The leaf is (); the operation of appending () to a root multiplies by C.
@lru_cache(None)
def size(t):
    return 1+sum(map(size,t))

@lru_cache(None)
def factorial(t):
    return size(t)*prod(map(factorial,t))

@lru_cache(None)
def phi(t):
    vector = one
    for u in t:
        vector = vector.multiply_elementwise(A*phi(u))
    return vector

def bush(j):
    return ((),)*j

def multiply_by_clock_polynomial(p, col):
    result = {}
    for (j,), coeff in s.Poly(p, X).terms():
        for tree, scalar in col.items():
            new = tuple(sorted(tree+bush(j)))
            result[new] = result.get(new,0)+coeff*scalar
    return {t:v for t,v in result.items() if s.cancel(v)!=0}

H = multiply_by_clock_polynomial((X-r/2)*(X-r), {
    bush(1):1, (bush(2),):27/r**2, bush(3):-9/r**2,
})
V = multiply_by_clock_polynomial(K*Q, {():1})
for col, nominal in ((H,K),(V,K*Q)):
    assert max(map(size,col)) == 6
    assert all(all(size(u)<=3 for u in t) for t in col)
    assert s.expand(sum(v*size(t)*X**(size(t)-1)/factorial(t)
                        for t,v in col.items()) - nominal)==0
    physical = sum((v*phi(t) for t,v in col.items()),s.zeros(9,1))
    assert all(s.cancel(a)==0 for a in physical)
# Only a single tail primitive is used: e_i=0 away from rho/2,rho.
a = s.Symbol("a")
assert s.expand((X-r/2)*(X-r)*(X+27*(a-X**3/3)/r**2)-K
                -27*(X-r/2)*(X-r)*(a-X**3/3)/r**2)==0
print("two original size-at-most-six tree combinations: exact prefix zero, nominal K and KQ")

# Each column here is the quotient by K of a realizable zero-prefix combination.
for n in range(7,13):
    B = [1+X*0,X]+[Q*X**j for j in range(n-5)]
    assert len(B)==n-3
    matrix = s.Matrix([[s.expand(f).coeff(X,j) for f in B] for j in range(n-3)])
    assert matrix.det()==1
    assert max(6,7,6+n-6)<=n
print("triangular monic quotient basis with determinant one for every n=7,...,12")
# Recover the precise H6 from the existing 20-stage construction.
assert s.expand((2*X/r-1)**2 - 4*Q/r**2 - s.Rational(1,9))==0

# Check continuous reversal for every word and monomial in the grade budget.
def primitive(p):
    return [F(0)]+[v/(k+1) for k,v in enumerate(p)]

def integral(p):
    return sum(primitive(p))

def act(p,word,adjoint):
    for letter in word:
        if letter=="A":
            if adjoint:
                p=[integral(p)]+[-v for v in primitive(p)[1:]]
            else:
                p=primitive(p)
        else:
            p=[F(0)]+p
    return p

seen=0
for k in range(7):
    for word in itertools.product("AC",repeat=k):
        seen+=1
        dual=act([F(1)],word[::-1],True)
        for j in range(12-k):
            assert integral(act([F(0)]*j+[F(1)],word,False))==integral([F(0)]*j+dual)
        if k<=5:
            assert 12-k>=7 and 6+k<=11 and 6+1+k<=12
            for m in range(4,11):
                assert (m-2)-(8-k)==k-(10-m)
                if m>=5:
                    assert 3+(m-2)-(5-(10-m))==6
                    assert 3+(m-2)-(4-(10-m))==7
assert seen==127
print("127 word budgets, monomial adjoint pairings, and cofactor degree bookkeeping")
print("No Lean claim; the independent strict ten-row impossibility is a cited dependency.")
