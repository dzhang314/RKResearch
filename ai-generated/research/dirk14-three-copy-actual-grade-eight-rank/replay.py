#!/usr/bin/env python3
"""Positive-integral budgets and exact restored rank/commutator illustration."""
import sympy as S

Q = S.Rational
X = S.symbols("X")
for p in range(11, 15):
    assert p-8+4+3 == p-1
    assert p-8+1+4+2 == p-1
    assert (p-7)+1 == p-6
gram = S.Matrix([[Q(1, (i+j+1)*(i+j+2)) for j in range(7)] for i in range(7)])
assert all(gram[:i, :i].det()>0 for i in range(1, 8))
print("Degree p-1 scalar transfer and strict (1-X) Gram checked without an origin guard.")

old = [Q(1), Q(2, 3), Q(1, 3)]
xx = [Q(i, 17) for i in range(12)]
B = S.prod(X-t for t in old)
F = B**2
sig = -S.diff(F,X)
sigma = S.Matrix([sig.subs(X,x) for x in xx])
assert all(sigma) and len(set(old+xx))==15
values = S.Matrix([F.subs(X,x) for x in xx])
N0 = S.diag(*(t/u for t, u in zip(values, sigma)))
N = N0.copy()
N[0,1] += sigma[2]
N[0,2] -= sigma[1]
assert N0*sigma==N*sigma==values
assert all(N[i,j]==0 for i in range(12) for j in range(i))
P4 = S.Matrix([[B.subs(X,x)*x**j for j in range(5)] for x in xx])
U = P4[:,:4]
assert U.rank()==4 and P4.rank()==5
assert P4.row_join(N0*U).rank()==7 and P4.row_join(N*U).rank()==8
C = S.diag(*xx)
assert (N0*C-C*N0)*sigma == S.zeros(12,1)
assert P4.row_join((N*C-C*N)*sigma).rank()==6
print("Literal reverse-order N restore: diagonal rank 7, two causal taps give rank 8 and live commutator.")

def J(f):
    return S.Poly(f,X).integrate()
xall=xx+old
weights=[]
for x in xall:
    j=J(S.prod((X-t)/(x-t) for t in xall if t!=x))
    weights.append(j.eval(1)-j.eval(0))
assert all(sum(w*x**j for w,x in zip(weights,xall))==Q(1,j+1) for j in range(15))
D0=N.T*S.Matrix(weights[:12])-C*S.Matrix(weights[:12])
assert D0.dot(sigma)==0
assert D0.dot(U[:,0])<0
print("Signed scalar quadrature through degree 14; the actual D0(B) test strictly fails.")
