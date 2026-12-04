"""Exact three reverse chronologies, with no interpolation assumption on L5."""
import sympy as S
x,y,z,v,d,g,a,b,c=S.symbols("x y z v d g S1 Sy Sz")
f=S.factor
def matrix(eq, variables):
    mat,rhs=S.linear_eq_to_matrix(eq,variables)
    return mat,mat.row_join(rhs)
def red(eq,var):
    sol=S.solve(eq[0],var)[0]
    return [S.expand(q.subs(var,sol)) for q in eq[1:]]
def project(eq,variables,gates,expected):
    A,B=matrix(eq,variables)
    one=f(A[:2,:].det()/gates[0]); two=f(A[[0,2],:].det()/gates[1])
    assert one!=0 and two!=0 and not (one.free_symbols|two.free_symbols)&{x,v,d,g}
    print("minor multipliers:",one,two)
    det=f(B.det())
    factor=f(det/expected)
    assert factor and not (factor.free_symbols&{x,v,d,g})
    print("augmented multiplier:",factor)
def forced(A,B,yp,xp,bad):
    res=f(S.resultant(A,B,x)); print("chronological minor resultant:",res)
    assert f(res/bad).is_number and f(res/bad)!=0
    a0=f(A.subs(y,yp)); b0=f(B.subs(y,yp))
    assert S.gcd(S.Poly(a0,x),S.Poly(b0,x)).monic()==S.Poly(x-xp,x).monic()
# I: second feature on the normalized single clock 1 before first off score y.
k=1/(3-2*y); gamma=y*y*(2*y-3)/4
eq=[a+y*b-x*x*v/2-d,
    a+y*y*b-x**3*v/3-S.Rational(2,3)*(d-g),
    a+y**3*b-x**4*v/4-d/2-(-1+k*(y-1)*(x-1))*g,
    -g/2-a/4+gamma*b-k*(x-1)*g]
m1=3*x*y-3*x-4*y*y+5*y; m2=3*x-2*y*y+y
project(red(eq,a),[g,b],[m1,m2],(x-1)*(-2*d*y*y+4*d*y+3*v*x*x*(x-y)**2))
forced(m1,m2,2,2,y*(y-2)*(2*y-3))
assert gamma.subs(y,2)!=0
# II: first off y, then second independent feature on normalized clock 1.
kap=4*y/3-2; eta=-y**2/4; zet=(2-3*y)/(4*y); k=y/(3*y-2)
eq=[a+y*b-x*x*v/2-d,
    a+y*y*b-x**3*v/3-S.Rational(2,3)*d-kap*g,
    a+y**3*b-x**4*v/4-d/2-(y*y-2-k*(y-1)*(x-y))*g,
    zet*a+2*zet*g+eta*b-k*(x-y)*g]
m1=3*x*y-3*x-5*y+4; m2=3*x*y+y-2
project(red(eq,a),[g,b],[m1,m2],(x-1)*((12*y*y-14*y+4)*d+3*v*x*x*y*(x-1)*(x-y)))
forced(m1,m2,S.Rational(1,2),1,(2*y-1)*(3*y-2))
assert zet.subs(y,S.Rational(1,2))!=0
# III: first two distinct off scores y,z, then the second local feature or none.
k=y/(3*y-2*z); gamz=z*z*(2*z-3*y)/(4*y)
eq=[-2*g+y*b+z*c-x*x*v/2-d,
    -2*g+y*y*b+z*z*c-x**3*v/3-S.Rational(2,3)*d-kap*g,
    -2*g+y**3*b+z**3*c-x**4*v/4-d/2-(y*y-2-k*(y-z)*(x-y))*g,
    eta*b+gamz*c-k*(x-y)*g]
M,B=matrix(red(eq,b),[g,c]); det=f(B.det())
m1=3*x*y-3*x*z-5*y*z+4*z*z; m2=3*x*y+y*z-2*z*z
for m,n in ((M[:2,:].det(),m1),(M[[0,2],:].det(),m2)):
    q=f(m/n); assert q and not (q.free_symbols & {x,v,d,g}); print("minor multiplier:",q)
v0=f(det.subs(d,0)/(3*v*x*x*y*(x-y)*(x-z)**2))
a0=f(det.subs(x,1)/(3*y*(1-y)*(1-z)**2*(v+2*d)))
assert v0==a0!=0 and not (v0.free_symbols & {x,v,d,g}); print("two augmented multipliers:",v0,a0)
forced(m1.subs(z,1),m2.subs(z,1),S.Rational(1,2),1,(2*y-1)*(3*y-2))
assert f(gamz.subs(y,z/2))!=0
print("Only resonances I: x=y=2, II: x=1=2y, III: x=z=2y (before restoring the nonzero physical scale).")
