from math import prod
from sympy import Rational as Q, symbols, Poly, integrate
X=symbols("X")
for n in (7,8):
    a=[Q(i,2*n+1) for i in range(1,n+1)]
    c=[1/prod(x-y for j,y in enumerate(a)if i!=j)for i,x in enumerate(a)]
    for j in range(n):
        assert sum(v*x**j for v,x in zip(c,a,strict=True))==int(j==n-1)
    p=1+2*X-X**2+7*X**3
    assert sum(v*x**(n-4)*p.subs(X,x)for v,x in zip(c,a,strict=True))==7
print("Both exact cofactor degree budgets kill the cubic, at seven and eight off labels.")
