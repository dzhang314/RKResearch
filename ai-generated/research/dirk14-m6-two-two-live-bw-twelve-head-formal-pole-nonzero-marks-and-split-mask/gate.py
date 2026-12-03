#!/usr/bin/env python3
"""Recheck the anchored reflection and proper self primitive over the exact characteristic-zero field."""
from fractions import Fraction as F
import sys
from direct_number import D,K,trim
assert sys.argv[1:] in (["fast"],["direct"])
direct=sys.argv[1:]==["direct"]
# Coefficients of normalized shifted P_7, in increasing degree.
L=(-1,56,-756,4200,-11550,16632,-12012,3432)
assert tuple(F(i*L[i],56) for i in range(1,8))==D
if direct:
    a=K([0,1]); ar=1-a
    def eval_(p,x):
        s=K(0)
        for k in reversed(p):s=s*x+k
        return s
    def card(A):
        # G has one zero constant coefficient; divide by (X-A) in the
        # original degree-six parameter field, not by a concrete root.
        g=(F(0),)+D
        f=[eval_(g[i+1:],A) for i in range(7)]
        assert not (A*f[0])
        gp=eval_(f,A)
        return [z/gp for z in f]
    p=card(a); rp=card(ar); rho=eval_(p,K(1))
    from math import comb
    reflect=[(-1)**i*sum(rp[j]*comb(j,i) for j in range(i,7)) for i in range(7)]
    assert not any((p[i]-rho*(D[i] if i<len(D) else 0))-reflect[i] for i in range(7))
    for aa,pp in [(a,p),(ar,rp)]:
        ll=eval_(L,aa)
        omega=K(1)/(56*ll*ll)
        ip=eval_([K(0)]+[pp[i]/(i+1) for i in range(7)],aa)
        assert not (2*ip-omega+K(F(1,56)))
else:
    import sympy as S
    a,x=S.symbols('a x')
    D0=sum(S.Rational(str(c))*a**i for i,c in enumerate(D))
    def mod(z):return S.rem(z,D0,a)
    la=sum(c*a**i for i,c in enumerate(L))
    g=x*D0.subs(a,x)
    def card(z):
        tmp=S.div(g,x-z,x)[0]
        vals=S.Poly(tmp,x).all_coeffs()[::-1]
        gp=mod(tmp.subs(x,z))
        inv=S.invert(gp,D0,a)
        return sum(mod(v*inv)*x**i for i,v in enumerate(vals))
    p=card(a); pr=card(1-a); rho=p.subs(x,1)
    expr=S.Poly(p-rho*D0.subs(a,x)-pr.subs(x,1-x),x)
    assert all(mod(c)==0 for c in expr.all_coeffs())
    for aa,pp in [(a,p),(1-a,pr)]:
        ll=mod(la.subs(a,aa))
        ip=mod(S.integrate(pp,x).subs(x,aa))
        omega=S.invert(mod(56*ll*ll),D0,a)
        assert mod(2*ip-omega+S.Rational(1,56))==0
print("Exact reflected anchored B6 cardinal and both characteristic-zero self-primitive identities verified.")
