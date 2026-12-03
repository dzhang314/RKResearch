"""Exact identities for the two possible exceptional-donor chronologies."""
import sympy as s
n,a,k,v,u,b,d,j=s.symbols("n a k v u b d j")
D,E=s.symbols("D_j D_j1")
r0=n*a*D-((n+1)*a-1)*E
r1=(n*k-1)*E-n*k*v*D
fac=a*(n*k-1)-k*v*((n+1)*a-1)
assert s.expand(a*r1+k*v*r0-fac*E)==0
assert s.factor(s.diff(fac,n)-a*k*(1-v))==0
print("First chronology: only one of three successive differences can survive the nonconstant affine factor; the earlier three differences must vanish.")
L=(u-1)*b*u/a+(u*(j+2)-(j+1))*d
assert s.simplify(L-((b*u/a+(j+2)*d)*u-(b*u/a+(j+1)*d)))==0
def delta2(f):return s.factor(f.subs(j,3)-2*f.subs(j,2)+f.subs(j,1))
assert delta2(L)==0 and delta2(u*u/(a*(j+2)))==u*u/(30*a)
print("Second chronology: the two second differences are 0 and u^2/(30a), so the actual moment identities cannot all hold.")
