#!/usr/bin/env python3
"""Exact two-head-only visible-first rank-three coefficient obstruction."""
import sys
import sympy as S
mode=sys.argv[1] if len(sys.argv)>1 else "standard"
assert mode in ("standard","direct")
x,r,t=S.symbols("x r t")
Q=S.Rational
K=S.QQ.frac_field(r,t)
P=lambda a:S.Poly(a,x,domain=K)
X=P(x)

def J(p):
    if mode=="standard":
        return P(sum(c*x**(j+1)/Q(j+1) for (j,),c in p.terms()))
    return P(S.integrate(p.as_expr(),(x,0,x)))

def inv(f,U):
    if mode=="standard":return f.invert(U)
    # Independent linear-algebra inverse in the monic four-dimensional quotient.
    n=U.degree()
    M=S.Matrix(n,n,lambda i,j:((f*X**j)%U).nth(i))
    e=S.Matrix([1]+[0]*(n-1))
    c=M.inv()*e
    z=P(sum(c[j]*x**j for j in range(n)))
    assert (f*z)%U==P(1)
    return z

# D_s = scale*U_s(r), and the two remainder coefficients are
# c2*(r-1)*E_s/D_s and c3*(r-1)*F_s/D_s.
data=[
 (6,66,Q(3,10),Q(11,2),
      44*r*r-55*r*t-78*r+115*t-26, Q(11,4)),
 (7,99,Q(33,10),Q(99,20),
      5*r*r-6*r*t-8*r+11*t-2,Q(1,5)),
 (8,143,Q(11,210),Q(143,30),
      390*r*r-455*r*t-570*r+749*t-114,Q(65,6)),
 (9,1001,Q(143,56),Q(143,6),
      49*r*r-56*r*t-66*r+84*t-11,Q(1))
]
for ss,scale,c2,c3,E,final in data:
    s=Q(ss)
    u=x**4-20*x**3/(s+5)+120*x**2/((s+5)*(s+4))-240*x/((s+5)*(s+4)*(s+3))+120/((s+5)*(s+4)*(s+3)*(s+2))
    U=P(u); G=J(X*U)
    GI=inv(G,U)
    # Anchored degree-four interpolant of w=G/(x-r).
    pw=X*((G.exquo(X)*inv(X-P(r),U))%U)
    assert pw.degree()<=4 and pw.eval(0)==0
    assert ((X-P(r))*pw-G)%U==P(0)
    A=((X-P(t))*J(pw)*GI)%U
    D=scale*u.subs(x,r)
    F=(ss-3)*r-(ss-2)*t+1
    assert S.cancel(A.nth(2)-c2*(r-1)*E/D)==0
    assert S.cancel(A.nth(3)-c3*(r-1)*F/D)==0
    # No unknown real is specialized modulo a prime. All denominators are
    # covered by U(r) != 0 and the already nonzero rational factors.
    for j in (2,3):
        den=S.fraction(S.cancel(A.nth(j)))[1]
        for fac,pow_ in S.factor_list(den,r,t)[1]:
            assert S.Poly(D,r,t,domain=S.QQ).rem(S.Poly(fac,r,t,domain=S.QQ)).is_zero
    eliminated=S.cancel(E.subs(t,((ss-3)*r+1)/(ss-2))-final*(r-1)**2)
    assert eliminated==0 and final!=0
    print(f"Two head-only extras, s={ss}: quadratic/cubic coefficients force {final}*(rho-1)^2=0.")
