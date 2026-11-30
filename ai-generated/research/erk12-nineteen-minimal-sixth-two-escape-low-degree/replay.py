"""Exact oriented fixed-root primitives for the rank-eight low-degree exit."""
from itertools import combinations
from math import prod
import sympy as s

X,x,u,v=s.symbols("X x u v")
R=s.Rational
K=50*u*u*v*v-60*u*v*(u+v)*x+(15*(u*u+v*v)+75*u*v)*x*x-20*(u+v)*x**3+6*x**4
L=lambda j: x**(j+3)/R(j+3)-(u+v)*x**(j+2)/R(j+2)+u*v*x**(j+1)/R(j+1)
assert s.expand(L(1)*L(3)-L(2)**2-x**6*K/3600)==0
M=lambda j:x**(j+2)/R(j+2)-u*x**(j+1)/R(j+1)
assert s.expand(M(1)*M(3)-M(2)**2-x**6*(10*u*u-12*u*x+3*x*x)/720)==0
L5=s.Poly(s.legendre(5,2*X-1),X)
L6=s.Poly(s.legendre(6,2*X-1),X)
assert L5.eval(0)==-1 and L6.all_coeffs()==[924,-2772,3150,-1680,420,-42,1]
def at1(f):
    return sum(c/R(j+1) for (j,),c in s.Poly(f,X).terms())
assert all(at1(X**k*L5.as_expr())==0 for k in range(5))
assert all(at1(X**k*L6.as_expr())==0 for k in range(6))
p=193
roots=[37,47,51,143,147,157]
assert L6.LC()%p and 3600%p and len(set(roots))==6 and all(z and L6.eval(z)%p==0 for z in roots)
vals=[int(K.subs({x:a,u:b,v:c}))%p for a in roots for b,c in combinations([z for z in roots if z!=a],2)]
assert len(vals)==60 and prod(vals)%p==38
print("Legendre6: degree 6 at split prime 193, sixty oriented root tests, product 38")
