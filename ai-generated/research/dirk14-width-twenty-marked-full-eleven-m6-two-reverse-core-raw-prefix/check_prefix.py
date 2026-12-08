from itertools import permutations
from fractions import Fraction
from sympy import cancel, expand, symbols

x,a,b=symbols("x a b")
J=x*x*(x*x/4-(a+b)*x/3+a*b/2)
Jx=x**3*(x*x/5-(a+b)*x/4+a*b/3)
assert cancel(J.subs(x,a)*Jx.subs(x,b)-J.subs(x,b)*Jx.subs(x,a)-a**3*b**3*(a-b)**3/120)==0
L=(6*(a-b)**2*x-a*b*(a+b))/(5*(a-2*b)*(2*a-b))
F=a*a*b+a*b*b+(a*a-4*a*b+b*b)*x
assert cancel(Jx-L*J-x*x*(x-a)*(x-b)*F/(10*(a-2*b)*(2*a-b)))==0
D=a*a-4*a*b+b*b
c=-a*b*(a+b)/D
assert cancel(J.subs(x,c)-a**3*b**3*(a-2*b)*(a+b)**2*(2*a-b)*(5*a*a-14*a*b+5*b*b)/(12*D**4))==0
print("Exact three-clock rational primitive factorization and dead-third guard verified.")
coeff=[429,-1287,1485,-825,225,-27,1]
polyD=sum(k*x**(6-i) for i,k in enumerate(coeff))
assert expand(polyD-polyD.subs(x,1-x))==0 and polyD.subs(x,1)==1
for j in range(6):
    assert sum(Fraction(k,8-i+j)-Fraction(k,9-i+j) for i,k in enumerate(coeff))==0
print("Fixed derivative mesh symmetry, normalization and x(1-x) moments verified.")
for p,expected in [(1237,(462,1221)),(1361,(361,829))]:
    def poly(z):
        value=0
        for k in coeff:
            value=(value*z+k)%p
        return value
    roots=[z for z in range(p) if poly(z)==0]
    assert len(roots)==6 and 0 not in roots and 1 not in roots and coeff[0]%p
    grid=roots+[1]
    v3=[(r*r*s+r*s*s+(r*r-4*r*s+s*s)*t)%p for r,s,t in permutations(grid,3)]
    v2=[(5*r*r-14*r*s+5*s*s)%p for r,s in permutations(grid,2)]
    assert len(v3)==210 and len(v2)==42 and all(v3) and all(v2)
    def prod(vals):
        q=1
        for v in vals:
            q=q*v%p
        return q
    assert (prod(v3),prod(v2))==expected
    print(f"p={p}: 210 triples, 42 pairs, products {prod(v3)}, {prod(v2)}.")
