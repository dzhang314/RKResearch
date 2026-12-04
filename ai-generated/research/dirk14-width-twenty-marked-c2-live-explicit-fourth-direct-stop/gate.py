"""Eliminate the fifth head by cross-comparing two original marked primitives."""
import sys
import sympy as s
mode=sys.argv[1]
assert mode in ("fast","direct")
x,z=s.symbols("x z")
U=x**3-12*x*x/(7-z)+36*x/((7-z)*(6-z))-24/((7-z)*(6-z)*(5-z))
V=s.cancel((x-1)*U)
W=s.cancel(x*x*((1-x)*s.diff(U,x)+z*U))
f=s.expand(x*V)
h=s.cancel(W-s.Poly(W,x).LC()*f)
assert s.degree(h,x)<=4 and h.subs(x,0)==0 and s.rem(W-h,V,x)==0
J=lambda g:s.Poly(g,x).integrate().as_expr()
qf=-(3*z-7)/(15*(z-3)*(z-2))+x/(6*(z-2))
qtf=-(7*z-13)/(105*(z-3)*(z-2)*(z-1))-(7*z-13)*x/(42*(z-2)*(z-1))+x*x/(7*(z-1))
qh=(z-4)/(5*(z-2))+x/(z-2)
qth=(z-4)/(15*(z-2)*(z-1))+(z-4)*(z-3)*x/(6*(z-2)*(z-1))+x*x/(z-1)
truth=[qf,qtf,qh,qth]
if mode=="fast":
    inverse=s.invert(W,V,x)
    original=[s.rem(J(p)*inverse,V,x)for p in (f,x*f,h,x*h)]
    assert all(s.cancel(a-b)==0 for a,b in zip(truth,original))
    computed=J(J(f))*(x*qh-qth)-J(J(h))*(x*qf-qtf)
    assert s.cancel(computed-x**3*V*(x-1)**2/(42*(z-2)*(z-1)))==0
else:
    K=s.QQ.frac_field(z)
    P=lambda v:s.Poly(v,x,domain=K)
    for profile,quo in zip((f,x*f,h,x*h),truth):
        assert (P(J(profile))-P(W)*P(quo)).rem(P(V)).is_zero
    F=P(J(J(f)));H=P(J(J(h)))
    E=(F*P(x*qh-qth)-H*P(x*qf-qtf)).mul_ground(42*(z-2)*(z-1))
    assert E==P(x**3*V*(x-1)**2)
print("Cross-eliminated fifth-head primitive is t^3 V(t) (t-1)^2 / [42 (sigma-2)(sigma-1)].")
