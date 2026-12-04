#!/usr/bin/env python3
"""Replay the distinct first/second proper receiver rank tests."""
from flint import fmpq_poly, fq_default_ctx, fq_default_poly_ctx
from sympy import Matrix, Poly, QQ, Rational, expand, symbols

prime=103
F=fq_default_ctx(prime,4,"w")
polys=fq_default_poly_ctx(F)
X=polys.gen()
zero,one=F(0),F(1)

def fixed_grid(x):
    g=(x*(x-1))**8
    for _ in range(9):
        g = g.derivative()
    return g/g[7]

q=fixed_grid(fmpq_poly([0,1]))
assert all(int(c.denominator)%prime for c in q)
g=fixed_grid(X)
assert g==polys([F(int(c.numerator)%prime)/F(int(c.denominator)%prime) for c in q])
grid=[u for u,m in g.roots() if m==1]
assert len(grid)==len(set(grid))==7 and zero not in grid and one not in grid

def det(A):
    A=[r[:] for r in A]
    ans=one
    for j in range(len(A)):
        i=next((i for i in range(j,len(A)) if A[i][j]!=zero),None)
        if i is None:
            return zero
        if i!=j:
            A[i],A[j]=A[j],A[i]
            ans=-ans
        p=A[j][j]
        ans*=p
        for i in range(j+1,len(A)):
            w=A[i][j]/p
            for k in range(j,len(A)):
                A[i][k]-=w*A[j][k]
    return ans

s,t=symbols("s t")
rows=[[Rational(1,k+j+2)-t*Rational(1,k+j+1)
       for k in range(5)] for j in (1,2)]
rows += [[s**(k+4)*Rational(1,k+4)-(1+t)*s**(k+3)*Rational(1,k+3)
          +t*s**(k+2)*Rational(1,k+2) for k in range(5)],
         [-t**(k+3)*Rational(1,(k+2)*(k+3)) for k in range(5)]]
matrix=Matrix(rows)
known=Poly(s**2*t**3*(s-1)**2*(t-1)**2,t,s,domain=QQ)
stripped=[]
for indices, d in [((0,1,2,3),4),((0,1,2,4),5)]:
    expression=matrix[:,indices].det(method="domain-ge")
    raw=Poly(expand(expression),t,s,domain=QQ)
    f,remainder=raw.div(known)
    assert remainder.is_zero and f.degree(t)==d
    stripped.append(f)

def specialize(poly,s_value):
    coeffs=[zero]*(poly.degree(t)+1)
    for (t_power,s_power), coeff in poly.terms():
        a,b=coeff.as_numer_denom()
        assert int(b)%prime!=0
        coeffs[t_power] += F(int(a)%prime)/F(int(b)%prime)*s_value**s_power
    return polys(coeffs)

n=0
for a in grid:
    for b in grid:
        if a==b:
            continue
        rows=[[a**(k+j+1)/F(k+j+1) for k in range(5)] for j in (1,2,3)]
        rows.extend([[b**(k+j+2)/F(k+j+2)-a*b**(k+j+1)/F(k+j+1)
                      for k in range(5)] for j in (1,2)])
        assert det(rows)!=zero, (a,b)
        f0,f1=(specialize(f,b/a) for f in stripped)
        assert (f0.degree(),f1.degree())==(4,5), (a,b,f0,f1)
        assert f0.gcd(f1).degree()==0, (a,b,f0.gcd(f1))
        n+=1
assert n==42
print("Distinct ordered first/second proper Lobatto receivers: 42/42 nonsingular five-moment determinants.")
print("Both repeats earlier: 42/42 coprime stripped minors of degrees four and five at prime 103.")
