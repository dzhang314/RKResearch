"""Exact degree and trace sanity checks on a rational five-copy fixture."""
from sympy import Matrix, Poly, Rational as Q, diff, prod, symbols

x=symbols("x")
X=[Q(1),Q(6,7),Q(5,7),Q(2,7),Q(0)]
B=prod(x-y for y in X)
def integral(p):
    return sum(c/(n[0]+1) for n,c in Poly(p,x).terms())
def J(p):
    return sum(c*x**(n[0]+1)/(n[0]+1) for n,c in Poly(p,x).terms())
V=[diff(B*x**j,x) for j in range(3)]+[-B*x**j for j in range(2)]
M=Matrix([[integral(r*x**(j+1)/(j+1)) for j in range(7)] for r in V])
N=Matrix([[-integral(B*x**(k+j)) for j in range(7)] for k in range(3)]
         +[[-integral(B*x**(k+j+1)/(j+1)) for j in range(7)] for k in range(2)])
assert M==N and M.rank()==5
K=[sum(c*x**j for j,c in enumerate(w)) for w in M.nullspace()]
assert len(K)==2
I=[-Poly(J(B*x**j)-J(B*x**j).subs(x,1),x).rem(Poly(B,x)).as_expr() for j in range(2)]
assert all(t.subs(x,1)==0 and all(integral(p*t)==0 for p in K) for t in I)
A=Matrix([[1]*5]+[[integral(p*x**j) for j in range(5)] for p in K])
assert A.rank()==3
assert Matrix([[Poly(g,x).nth(j) for g in I] for j in range(5)]).rank()==2
print("Exact five-site fixture: old rank five, two-dimensional moment kernel, and full affine primitive trace family.")

# An old unit coordinate at the fifth clock leaves both lower traces zero.
c=[1-y for y in X]
jets=Matrix([[z**j for j in range(8)] for z in c[:4]]
            +[[0]+[j*z**(j-1) for j in range(1,8)] for z in c[:4]])
assert jets.det()!=0
print("Exact four double-root constraints kill every degree-at-most-seven primitive.")

# The original two-copy correction conic manifested the same issue one row earlier.
a,b,d,e=symbols("a b d e")
C3=prod(x-z for z in c[:3])
F=C3**2*(a+b*x)
G=C3**2*(d+e*x)
assert Poly(diff(G,x)*F-diff(F,x)*G-C3**4*(a*e-b*d),x).is_zero
print("Two-copy Wronskian identity agrees with the general causal obstruction.")
