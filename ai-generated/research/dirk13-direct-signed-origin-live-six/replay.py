#!/usr/bin/env python3
"""Exact rational/radical replay of the signed scalar rule and six physical rows."""
from fractions import Fraction as F
import sympy as sp

X = sp.symbols("X")
q = 34320*X**7-84084*X**6+57816*X**5+10230*X**4-28200*X**3+11700*X**2-1768*X+77
j = lambda n: sp.jacobi(n, 1, 1, 2*X-1)
assert sp.expand(q-3*(j(7)+4*j(6)-sp.Rational(17,18)*j(5))) == 0

def integral(p):
    return sum(coef / (m + 1) for (m,), coef in sp.Poly(p, X).terms())

intervals = [
    (F(-67,100), F(-66,100)), (F(7,100), F(8,100)),
    (F(22,100), F(23,100)), (F(42,100), F(43,100)),
    (F(63,100), F(64,100)), (F(81,100), F(82,100)),
    (F(94,100), F(95,100)),
]
for lo, hi in intervals:
    assert q.subs(X, lo) * q.subs(X, hi) < 0
assert all(a[1] < b[0] for a,b in zip(intervals,intervals[1:]))
assert q.subs(X, 0) * q.subs(X, 1) != 0
for k in range(5):
    assert integral(X*(1-X)*q*X**k) == 0
b0 = integral((1-X)*q)/q.subs(X,0)
b1 = integral(X*q)/q.subs(X,1)
assert b0 == F(1,49) and b1 == F(10,637)
h = 1716*X**6 - 4752*X**5 + 4950*X**4 - 2400*X**3 + 540*X**2 - 48*X + 1
U = h.subs(X,1-X).expand()/7
assert U.subs(X,0) == 1 and U.subs(X,1) == F(1,7)
for k in range(7):
    assert integral(U*X**k) == (b0 if k == 0 else 0)
assert integral(U*U) == b0
print("Seven real isolated scalar roots, degree-12 signed quadrature, origin 1/49, terminal 10/637.")
print("Exact reflected degree-six Christoffel profile and nonzero isotropic live-vector certificate.")

# Physical rows normalized to the first nonzero weighted clock 1.
# For the full scalar rule take anchor a as the root in (42/100,43/100)
# and scale every prefix A entry and clock by a.
K = sp.QQ.algebraic_field(sp.sqrt(6),sp.sqrt(31))
rat = lambda n, m=1: K.convert(sp.Rational(n,m))
zero, one = rat(0), rat(1)
sqrt6, sqrt31 = map(K.from_sympy,(sp.sqrt(6),sp.sqrt(31)))
dirty = rat(-1,4)
u,v = rat(3,5)-sqrt6/rat(10),rat(3,5)+sqrt6/rat(10)
oldclock = rat(-1,2)
clocks = [zero,dirty,u,v,one,oldclock]
assert len(set(clocks)) == len(clocks)
def poly_mul(p,q):
    ans = [zero]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q):
            ans[i+j] += a*b
    return ans

def cardinal(xs,i):
    a = xs[i]
    out = [one]
    for j,b in enumerate(xs):
        if j != i:
            out = poly_mul(out,[-b/(a-b),one/(a-b)])
    return out

def recovery(xs,moments):
    # j=1,..,n moment data, all n clocks nonzero and distinct.
    return [sum((a*b for a,b in zip(cardinal(xs,i),moments)),zero)/x for i,x in enumerate(xs)]

def read(row,power,nodes=clocks):
    return sum((a*x**power for a,x in zip(row,nodes)),zero)

radau = [zero,u,v]
weights = [sum((x/rat(j+1) for j,x in enumerate(cardinal(radau,i))),zero) for i in range(3)]
for j in range(5):
    assert read(weights,j,radau) == rat(1,j+1)
H = [one,-weights[1]/weights[2]]
beta = u**3/(rat(6)*dirty*(u-dirty))
A = [[zero], [dirty/rat(2),dirty/rat(2)]]
shape4,shape5,shapeAh,shape6,shapeAch = [],[],[],[],[]
def append_ghost(i, taps, hi):
    t = clocks[i]
    row = [zero, beta*hi]+[x*hi for x in taps]
    assert len(row) == i+1
    row[0] = t-sum(row,zero)
    A.append(row)
    assert read(row,1) == t**2/rat(2)
    assert read(row,2) == t**3/rat(3)
    shape4.append((read(row,3)-t**4/rat(4))/hi)
    shape5.append((read(row,4)-t**5/rat(5))/hi)
    shape6.append((read(row,5)-t**6/rat(6))/hi)
    hh = [zero,zero,*H[:2],zero]+([hi] if i == 5 else [])
    shapeAh.append(sum((x*y for x,y in zip(row,hh)),zero)/hi)
    shapeAch.append(sum((x*y*z for x,y,z in zip(row,hh,clocks)),zero)/hi)
for i,t in enumerate((u,v),2):
    hi = H[i-2]
    mom = [t**(j+1)/rat(j+1)/hi-beta*dirty**j for j in range(1,i)]
    append_ghost(i,recovery([u,v][:i-1],mom),hi)
assert shape4[0] == shape4[1]
A.append([weights[0],zero,weights[1],weights[2],zero])
assert all(read(A[4],j) == rat(1,j+1) for j in range(5))
radauE6 = read(A[4],5)-rat(1,6)
radauAch = weights[1]*u+weights[2]*H[1]*v
assert radauE6 == rat(-1,600)
assert weights[1]+weights[2]*H[1] == zero
assert radauAch == weights[1]*(u-v) != zero

def affine(pair,t):
    return pair[0]+(t-u)*(pair[1]-pair[0])/(v-u)

# For k=1/h_t, the first four moments give a_j^{0}+k a_j^{1}.
# Multiplying the fifth requirement A h/h=affine by k yields a quadratic.
t = oldclock
xs = [u,v,one,t]
r0 = [-beta*dirty**j for j in range(1,5)]
r0[2] += shape4[0]
r0[3] += affine(shape5,t)
r1 = [t**(j+1)/rat(j+1) for j in range(1,5)]
a0,a1 = recovery(xs,r0),recovery(xs,r1)
C2 = a1[0]+H[1]*a1[1]
C1 = a0[0]+H[1]*a0[1]+a1[3]-affine(shapeAh,t)
C0 = a0[3]
assert C2 == rat(27,368)+rat(9,46)*sqrt6
assert C1 == rat(-259,230)
assert C0 == rat(-33,14375)+rat(88,14375)*sqrt6
assert C1**2-rat(4)*C0*C2 == rat(31,25)
k = (-C1+sqrt31/rat(5))/(rat(2)*C2)
assert k != zero and C2*k*k+C1*k+C0 == zero
ht = one/k
append_ghost(5,[a+k*b for a,b in zip(a0,a1)],ht)
assert shape4[2] == shape4[0]
assert shape5[2] == affine(shape5,t)
assert shapeAh[2] == affine(shapeAh,t)
assert all(read(row,0) == c for row,c in zip(A,clocks))
assert all(read(row,1) == c**2/rat(2) for row,c in zip(A,clocks))
assert read(A[1],2)-dirty**3/rat(3) == dirty**3/rat(6) != zero
print("Six literal DIRK rows (origin, dirty, two ghosts, live anchor, third ghost).")
print("Checked C(2), low births and dirty/ghost actions; anchor E6 = -1/600 before scaling.")
print("New ghost inverse-amplitude discriminant 31/25; exact real continuation.")
