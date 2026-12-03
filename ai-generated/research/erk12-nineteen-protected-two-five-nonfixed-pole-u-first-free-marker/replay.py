#!/usr/bin/env python3
"""Exact original free-pole scalar checks; includes the fifth-clean fit."""
from sympy import (
    Poly, cancel, degree, expand, factor, factor_list, fraction, gcd,
    integrate, invert, rem, resultant, symbols,
)


y, X, t, s, W = symbols("y X t s W")
H = y*y+y-8
sig = (8*y*y-10*y-20)/H
N = y*(y-10)*(y-5)*(3*y*y-6*y-2)
D = 6*y**5-57*y**4+131*y**3+210*y*y-920*y+600
quad = 3*y*y-6*y-2
rad = y**3-2*y*y-14*y+20
rep = 3*y**3-27*y*y+79*y-70
R4 = ((3*y**3+9*y**2-32*y-10)*X**4+(-54*y**3+18*y**2+216*y+60)*X**3
      +(285*y**3-420*y**2-490*y-100)*X**2+(-600*y**3+1200*y**2+400*y)*X
      +440*y**3-1000*y**2)


def ident(lhs, rhs):
    assert cancel(lhs-rhs) == 0


def P(v):
    return 3*v*v-15*v+20


def Q(v):
    return v*v-6*v+10


def D5(v):
    return 132*v**5-330*v**4+300*v**3-120*v*v+20*v-1


def W0(v):
    return -v**3*P(v)/12


def verify_recurrence():
    tau = 3*(s-2)/(20-8*s)
    A = X*X-s*X+(8*s-20)/3
    E0 = X*X*(X-1)*(X-2)**2
    E1 = X*(X-1)*(X-2)*(1+tau*X)
    JE0, JE1 = [integrate(expand(g),X) for g in (E0,E1)]
    Sc = 2+2*(s-4)*(X-2)/(3*(s-5))
    ell = 4+2*(s-10)*(X-2)/(3*(s-5))
    D1 = 3*(-5*X*s+20*X+s*s+3*s-30)/(20*(s-5)*(2*s-5))
    g = (X-1)*(1+tau*X)/(X*(X-2))
    G = -3*(X-1)/(4*(2*s-5))

    def modrat(f):
        n,d = fraction(cancel(f))
        return rem(n*invert(d,A,X),A,X)

    ident(modrat(-JE0/W0(X)),Sc-2)
    ident(modrat(-JE1/W0(X)),D1)
    ident(D1.subs(X,2),-tau/5)
    ident(modrat(g),G)
    ident((s-5).subs(s,sig),P(y)/H)
    ident((2*s-5).subs(s,sig),y*(11*y-25)/H)
    U = 4*(W-W0(X))/5
    U1 = Sc*W-(2*(X**5-W)/5+X**4-8*X**3/3-X**6/6)
    V = ell*W/4+X**4*Q(X)/24
    Wy = (-X**4*Q(X)/(6*ell)).subs(X,y)
    dy = ((Wy-W0(y))/(y*y*(y-2)**2)).subs(s,sig)
    gdiff = (g-G).subs(X,y).subs(s,sig)
    mu = 6*(y-1)*(y*y-y-5)/(5*y*y*(11*y-25))
    ident(dy,5*y*P(y)/(24*(y*y-y-5)))
    ident(gdiff,mu*dy)
    ident(JE0+(Sc-2)*W,U1-3*U)
    slope = -3/(4*(2*s-5))
    intercept = G.subs(X,-2)
    lhs = JE1+D1*W-intercept*U-slope*U1-mu*V
    ident(lhs.subs(s,sig),
          (X*X*P(y)*R4-4*(X*D-N)*W)/(40*y*y*(11*y-25)*P(y)))
    Wx = X*X*P(y)*R4/(4*(X*D-N))
    charge = ((g-G)-mu*(Wx-W0(X))/(X*X*(X-2)**2)).subs(s,sig)
    C = 3*X*X*y*y+3*X*X*y-24*X*X-24*X*y*y+30*X*y+60*X+44*y*y-100*y
    lin = 3*X*y**3+X*y*y-60*X*y+50*X+y**3-15*y*y+50*y
    ident(charge,-(X-y)*quad*lin*C/(4*X*y*y*(X-2)*(11*y-25)*(X*D-N)))
    assert gcd(D,N) == 1
    ident(2*D-N,3*P(y)*rad)
    ident(y*D-N,2*y*(y*y-y-5)*rep)


def exact_markers():
    A = X*X-sig*X+(8*sig-20)/3
    ell_y = -4*y*(y*y-y-5)/(3*P(y))
    m = cancel((8*D5(t*X)-X*X*P(X)*D5(2*t))/(X-2))
    assert fraction(m)[1] == 1
    m1,m0 = Poly(rem(m,A,X),X).all_coeffs()
    q1,q0 = Poly(rem(X*X*P(X),A,X),X).all_coeffs()
    m_y = 8*ell_y*D5(t*y)-2*y**3*Q(y)*D5(2*t)
    q_y = 2*(y-2)*y**3*Q(y)
    B = []
    for u,v,sc,dd in [(m1,q1,4*y*(y-2),3*H**3),(m0,q0,16*y*y*(y-2),9*H**3)]:
        num,den = fraction(factor(q_y*u-v*m_y))
        fp = Poly(num,t).primitive()[1].as_expr()
        assert expand(num-sc*fp) == 0 or expand(num+sc*fp) == 0
        assert expand(den-dd) == 0 or expand(den+dd) == 0
        B.append(fp)
    assert [(degree(g,y),degree(g,t)) for g in B] == [(10,5),(9,5)]
    Rproj = Poly(resultant(*B,t),y).primitive()[1].as_expr()
    assert degree(Rproj,y) == 95
    ff = factor_list(Rproj)[1]
    assert sorted((degree(g,y),m) for g,m in ff) == [
        (1,6),(1,15),(2,2),(2,5),(2,5),(2,15),(20,1),
    ]
    G20 = next(g for g,m in ff if degree(g,y)==20)
    fac = (y-2)**6*y**15*quad**2*Q(y)**5*P(y)**5*H**15*G20
    assert expand(Rproj-fac) == 0 or expand(Rproj+fac) == 0
    return B, G20, Rproj


def verify_singular(Rproj):
    rs = resultant(X*D-N,R4,X)
    B4 = 15*y**4-57*y**3-118*y*y+600*y-500
    B11 = (1179*y**11-22599*y**10+164775*y**9-463665*y**8-599650*y**7+7695596*y**6
           -18984616*y**5+5202980*y**4+64458800*y**3-138130000*y**2
           +120000000*y-39600000)
    ident(rs,5*y*y*rad*rep*B4*B11)
    assert gcd(Rproj,B4)==gcd(Rproj,B11)==1


if __name__ == "__main__":
    verify_recurrence()
    _, G20, Rproj = exact_markers()
    verify_singular(Rproj)
    print("degree-95 exact free-pole projection; 20 remains; singular true clean11 gcd 1,1")
