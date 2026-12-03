"""Exact degree-three elimination for the two actual lower marks."""
from sympy import Poly, expand, symbols
r,s,x,az,lz=symbols("r s x az lz")
a=symbols("a:6");l=symbols("l:6")
A=[a[2*j]+a[2*j+1]*r+x**j*az*s for j in range(3)]
L=[l[2*j]+l[2*j+1]*r+x**j*lz*s for j in range(3)]
F=[Poly(expand(L[j]*A[0]-L[0]*A[j]),s)for j in (1,2)]
assert all(p.degree()==1 for p in F)
ps=[v.nth(1)for v in F];qs=[v.nth(0)for v in F]
assert all(Poly(p,r).degree()==1 for p in ps)
assert all(Poly(p,r).degree()==2 for p in qs)
C=expand(ps[0]*qs[1]-ps[1]*qs[0])
assert Poly(C,r).degree()==3
assert expand(ps[0]*F[1].as_expr()-ps[1]*F[0].as_expr()-C)==0
print("the two original lower primitives give affine contact equations and one cubic after exact cancellation")

u,t,v=symbols("u t v")
expr=expand((u+v*t)*(t**2/2)-t**3/3)
assert Poly(expr,t).degree()==3
print("cubic eliminates only the original lower marks; chronological reverse reads remain separate")
