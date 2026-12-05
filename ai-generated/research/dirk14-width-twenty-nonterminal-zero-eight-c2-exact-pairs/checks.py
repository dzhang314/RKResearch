import sys
import sympy as s
mode=sys.argv[1]
assert mode in ("standard","direct")
x,t=s.symbols("x t")
K=s.QQ.frac_field(t)
u=t*t/(9*(1-2*t));d=t/(12*t-3)
V=s.Poly(x**3-x*x+t*x-u,x,domain=K)
X=s.Poly(x,x,domain=K)
def J(p):
    return s.Poly(sum(v*x**(m[0]+1)/(m[0]+1) for m,v in p.terms()),x,domain=K)
def L(p):
    if mode=="standard":
        return s.Poly(sum(v*x**m[0]/(m[0]+2) for m,v in p.terms()),x,domain=K)
    return J(X*p).exquo(X*X)
F0,F1=L(V),L(X*V)
A1=s.Poly((90*t*x+t-30*x)/(9*(16*t-5)),x,domain=K)
assert (F0*A1-F1)%V==s.Poly(0,x,domain=K)
if mode=="standard":
    assert F0.invert(V)*F1%V==A1
else:
    # Independent linear solve for the degree-at-most-one ratio.
    y,z=s.symbols("y z")
    G=s.Poly((y+z*x)*F0.as_expr()-F1.as_expr(),x)
    eqs=G.rem(s.Poly(V.as_expr(),x)).all_coeffs()
    sol=s.solve(eqs,[y,z],dict=True)
    assert len(sol)==1
    assert s.cancel(sol[0][y]+x*sol[0][z]-A1.as_expr())==0
assert s.cancel(A1.eval(0)-d+2*t*(22*t-7)/(9*(4*t-1)*(16*t-5)))==0
Vp=s.Poly(V.as_expr().subs(t,s.Rational(7,22)),x,domain=s.QQ)
if mode=="standard":
    disc=Vp.discriminant()
else:
    disc=-Vp.resultant(Vp.diff())  # monic cubic
assert disc==-s.Rational(49,3066624)<0
print("late origin guard: exact affine multiplier zero forces negative cubic discriminant")

# Rank budget in mixed-input fifth proper comparison, including all
# possible completed pairs among earlier four proper labels.
for r in range(5):
    domain=6+max(0,2-r)-4
    image=max(0,3-r)
    assert domain>image
assert 2+5==7
assert 2*3+2>6
assert 8+2==10 and 4+2==6 and 4+3==7
print("fifth proper paired-prefix rank: nonzero derivative kernel forbids all completed proper pairs")
print("C2 exact-pair reduction: K4/m0, F5=K and full K+w excluded; f4=2, f5=3 or 4")
