#!/usr/bin/env python3
"""Exact scalar arithmetic for the u-first physical-11 pole exit."""
from sympy import (
    Poly, Rational, cancel, degree, diff, expand, factor, fraction, gcd,
    integrate, rem, resultant, symbols,
)

a, y, X, S, R, e, t = symbols("a y X S R e t")


def ident(lhs, rhs):
    assert cancel(lhs - rhs) == 0


def P(X):
    return 3*X**2 - 15*X + 20


def W0(X):
    return -X**3*P(X)/12


def amp(X):
    return X**2*(X-2)**2


b = (8*a-20)/(3*a-8)
L = -(y-2)*(3*a-8)/P(a)
Sc = 2 + 2*(y-2)*(a-2)**2/P(a)
ell = factor(4*L+Sc+2)
Wy = factor(-y**4*(y*y-6*y+10)/(6*ell))
dW = factor(Wy-W0(y))
ident(dW, -5*(3*a-8)*y**3*(y-2)*(y-a)*(y-b)/(6*P(a)*ell))
den = a*a*y+4*a*a-10*a*y-10*a+20*y
ident(den, P(a)*ell/2)

E = X*(X-1)*(X-2)*(X**2-S*X+R)
JE = integrate(expand(E), X)
D2 = (S-2)/5
Da = -JE.subs(X, a)/W0(a)
D = D2 + (y-2)*(Da-D2)/(a-2)
B = 4*a*(5-2*a)
K = 3*a*a-6*a-4
fit = {S: 2-K*R/B}
F1 = D.subs(y, b)*W0(b)+JE.subs(X,b)
ident(F1, 16*(a-2)**2*(2*a-5)**2*(3*a-10)
      * (K*R+B*(S-2))/(a*(3*a-8)**6))

U = Rational(4,5)*dW
U1 = Sc*Wy-(2*(y**5-Wy)/5+y**4-8*y**3/3-y**6/6)
ka = factor((U1-(b+2)*U)/((a-b)*amp(a)))
kb = factor(((a+2)*U-U1)/((a-b)*amp(b)))
ident(ka*amp(a)+kb*amp(b), U)
ident((a+2)*ka*amp(a)+(b+2)*kb*amp(b), U1)
F2 = D*Wy+JE.subs(X,y)-ka*E.subs(X,a)-kb*E.subs(X,b)
C = ((3*a*a-24*a+44)*y**2+(3*a*a+30*a-100)*y-24*a*a+60*a)
ident(F2.subs(fit)/R,
      y*y*(y-a)*(y-2)*(3*a*y-8*a-8*y+20)*C/(48*a*(2*a-5)*den))

H = y*y+y-8
sn = 8*y*y-10*y-20
sig = sn/H
ident(a*b,(8*(a+b)-20)/3)
ident(C,(3*a-8)*((a+b-8)*y*y+(a+b+10)*y+20-8*(a+b)))
ident(8*H-sn,18*y-44)
assert H.subs(y,Rational(22,9)) == Rational(34,81)
ident(ell,4+2*(a+b-10)*(y-2)/(3*(a+b-5)))
ell_y = factor(4+2*(sig-10)*(y-2)/(3*(sig-5)))
ident(ell_y,-4*y*(y*y-y-5)/(3*P(y)))

ky1 = factor(ell.subs(y,e)/(4*dW))
Up = Rational(4,5)-ky1*amp(y)
U1p = Sc.subs(y,e)+Rational(2,5)-(y+2)*ky1*amp(y)
ka1 = factor((U1p-(b+2)*Up)/((a-b)*amp(a)))
kb1 = factor(((a+2)*Up-U1p)/((a-b)*amp(b)))
F3 = D.subs(y,e)-ka1*E.subs(X,a)-kb1*E.subs(X,b)-ky1*E.subs(X,y)

G = cancel(F3.subs(fit)/R*20*a*y*y*(2*a-5)*P(a))
assert fraction(G)[1] == 1
N = y*(y-10)*(y-5)*(3*y*y-6*y-2)
D0 = 6*y**5-57*y**4+131*y**3+210*y*y-920*y+600
A = X**2-sig*X+(8*sig-20)/3
left, right = Poly(rem(G, A.subs(X,a), a), a).all_coeffs()
ident(left, -4*y*(4*y*y-23*y+34)*(e*D0-N)/H**3)
ident(right, 8*y*(17*y*y-91*y+128)*(e*D0-N)/(3*H**3))
assert gcd(N,D0) == 1
assert 23**2-4*4*34 == -15

D5 = lambda v: 132*v**5-330*v**4+300*v**3-120*v*v+20*v-1
third = y**3-2*y*y-14*y+20
ident(2*D0-N,3*P(y)*third)
marker_X = cancel((8*(2*D0-N)*D5(t*X)-(D0*X-N)*X**2*P(X)*D5(2*t))/(X-2))
assert fraction(marker_X)[1] == 1
pn = []
for ff, scale in zip(Poly(rem(marker_X,A,X),X).all_coeffs(),(2,8),strict=True):
    nu, de = fraction(factor(ff))
    _, fp = Poly(nu,t).primitive()
    pp = Poly(fp,t,y).primitive()[1].as_expr()
    assert expand(nu-scale*P(y)*pp) == 0 or expand(nu+scale*P(y)*pp) == 0
    assert gcd(de,H) != 1 and gcd(de,P(y)) == 1
    # Its only y-dependent denominator is a power of H.
    assert all(g.monic().as_expr() == H
               for g,_ in Poly(de,y).factor_list()[1])
    pn.append(pp)

marker_y = cancel(8*(2*D0-N)*ell_y*D5(t*y)
                  -2*(D0*y-N)*y**3*(y*y-6*y+10)*D5(2*t))
ny, dy = fraction(marker_y)
assert dy.is_number
content, fp = Poly(ny,t).primitive()
ident(content,4*y*(y-2)*(y*y-y-5))
pn.append(Poly(fp,t,y).primitive()[1].as_expr())
assert [(degree(g,y),degree(g,t)) for g in pn] == [(9,5),(9,5),(7,5)]

R1 = Poly(resultant(pn[0],pn[1],t),y).primitive()[1]
R2 = Poly(resultant(pn[0],pn[2],t),y).primitive()[1]
assert (R1.degree(),R2.degree()) == (90,80)
assert R1.gcd(R2).monic().as_expr() == expand(third**5)
for prime in (13,23):
    rr = [Poly(g.as_expr(),y,modulus=prime) for g in (R1,R2)]
    assert [x.degree() for x in rr] == [90,80]
    assert rr[0].gcd(rr[1]) == Poly(third**5,y,modulus=prime)
print("exact padded degrees (90,80); primitive gcd is the forbidden cubic^5")
