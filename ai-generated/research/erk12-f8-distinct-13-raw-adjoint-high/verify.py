"""Exact Jacobi, interpolation and rank checks for the high adjoint gates."""
import sympy as S
from fractions import Fraction as F
from math import prod
X,b=S.symbols('X b')
Q=S.Rational
I=lambda f:S.integrate(f,(X,0,1))
def eq(a,b=0):
    assert S.factor(a-b)==0,(a,b)
def ortho(degree,weight):
    pp=[S.S(1)]
    for n in range(1,degree+1):
        h=X**n
        for p in pp:h-=I(h*p*weight)*p/I(p*p*weight)
        h=S.expand(h)
        assert S.Poly(h,X).LC()==1
        for k in range(n):eq(I(h*X**k*weight))
        pp.append(h)
    return pp
Qw=ortho(6,1-X)
for j in range(6):
    a=I(X*Qw[j]**2*(1-X))/I(Qw[j]**2*(1-X))
    h=(X-a)*Qw[j]
    if j:
        beta=I(Qw[j]**2*(1-X))/I(Qw[j-1]**2*(1-X))
        assert beta>0
        h-=beta*Qw[j-1]
    eq(h,Qw[j+1])
    eq(I((1-X)*Qw[j]),Q(1,2) if not j else 0)
norm=I((1-X)*Qw[5]**2)
assert norm>0
eq(I((X-1)*Qw[5]*X**5),-norm)
print('Exact Jacobi norms and all six transform recurrence coefficients')
A=S.Matrix(6,7,lambda i,j:Q(1,i+j+1)-b)
d0=A[:,:6].det();d1=A.extract(range(6),[0,1,2,3,4,6]).det()
assert S.gcd(d0,d1)==1
assert ortho(6,1)[6].subs(X,1)>0
print('Contact-one modified Gram has row rank six for all signed masses')
for n in [10,11]:
    t=[F(i*i+2*i-13,17) for i in range(n)]
    N=[prod(x-u for u in t if x!=u)for x in t]
    assert all(sum(x**k/d for x,d in zip(t,N))==int(k==n-1)for k in range(n))
print('Exact leading cardinal identities for both regular counts')
