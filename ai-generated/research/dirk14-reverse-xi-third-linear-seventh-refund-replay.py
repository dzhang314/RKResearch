#!/usr/bin/env python3
"""Augmented determinant and rank for the actual forward seventh passive fit."""
import sympy as S

X, Y, s, m = S.symbols("X Y s m")
Q = X*(X-1)*(X*X-s*X+m)
P0 = X*(m*s+(3*m-s*s)*X)
J = lambda p: S.integrate(p, X)
A, B, K = J(Q), J(X*Q), J((X-1)*P0)

def strip(F, G, mult):
    return S.cancel(mult*(F.subs(X,1)*G-G.subs(X,1)*F)/(X*X*(X-1)**2)).subs(X,Y)

H, L, M = strip(B,A,360), strip(A,K,720), strip(B,K,720)
G = (15*Y*m*m-4*Y*m*s*s-7*Y*m*s+3*Y*m+2*Y*s**3-Y*s*s
     +m*m*s-21*m*m+4*m*s*s+14*m*s-9*m-3*s**3+2*s*s)
A0 = 25*m*m-6*m*s*s-13*m*s+9*m+3*s**3-2*s*s
B0 = (-135*m**3+32*m*m*s*s+171*m*m*s-126*m*m
      -40*m*s**3-23*m*s*s+75*m*s-27*m+12*s**4-17*s**3+6*s*s)
assert S.expand(S.resultant(H,G,Y)-(s-m-1)*A0*B0) == 0
assert S.expand(S.resultant(H,Y*Y-s*Y+m,Y)+m*(s-m-1)*A0) == 0

def primitive(f, x):
    return S.Poly(f, x).clear_denoms()[1].primitive()[1].monic()

U = S.resultant(B0,S.resultant(G,L,Y),m)
V = S.resultant(B0,S.resultant(G,M,Y),m)
assert primitive(U,s) == primitive(s**5*(s-2)**2*(s-1)**2*(2*s-3)**4*(3*s-2)*(5*s-9)*(10*s-7),s)
assert primitive(V,s) == primitive(s**7*(s-2)**4*(s-1)**3*(2*s-3)**9*(3*s-2)**2*(10*s-7),s)

cases = [0,1,2,S.Rational(3,2),S.Rational(2,3),S.Rational(7,10)]
want = [[Y**2,m],[5*m-1],[S.Integer(1)],[Y-1,m-S.Rational(1,2)],
        [Y,m],[Y-S.Rational(3,5),m-S.Rational(1,10)]]
for a, ideals in zip(cases,want):
    F = S.groebner([f.subs(s,a) for f in (H,G,L,M)],Y,m,order="lex",domain=S.QQ)
    T = S.groebner(ideals,Y,m,order="lex",domain=S.QQ)
    assert F == T
    print("singular seventh minors:",a,[g.as_expr() for g in F.polys])

L7 = -1+56*X-756*X**2+4200*X**3-11550*X**4+16632*X**5-12012*X**6+3432*X**7
XD6 = X*S.diff(L7,X)/56
f=[]
for ratio in (S.Rational(1,5),S.Rational(1,2)):
    p = S.Poly(S.cancel((L7*XD6.subs(X,ratio*X)-XD6*L7.subs(X,ratio*X))/X),X)
    a = p.clear_denoms()[1].primitive()[1]
    b = S.Poly(a,X,modulus=1013)
    assert p.degree()==b.degree()==12 and int(b.LC())%1013==726
    f.append(b)
assert S.gcd(*f).as_expr()==1
print("fixed seventh ratio:",1013,[12,12],[726,726],1)

# Evaluate the augmented column using just the two literal old reads.
v, w = S.symbols("v w")
symmetric = {s:v+w, m:v*w}
def equal_roles(f, g):
    return S.expand((f-g).subs(symmetric)) == 0

D = (X*Y*(2*s*s-4*m*s-6*m)
     +(X+Y)*(15*m*m-3*m*s)+12*m*m*(1-s))
V = (A,B,K)
det = S.Matrix([[f.subs(X,1), f.subs(X,Y), f] for f in V]).det()
assert S.factor(det-Y**2*(Y-1)**2*X**2*(X-1)**2*(X-Y)*D/720) == 0
leader = 45*m*m-8*m*s*s-24*m*s+18*m+4*s**3-3*s*s
rhs = 3*m*((2*s+3)*m-2*s*s+s)
I = leader*Y-rhs
C1, C2 = w*(2*v-w)*(v-1), v*(v-2*w)*(w-1)
assert equal_roles(C1*D.subs(X,v)+C2*D.subs(X,w),(v-w)*v*w*I)
assert S.factor(leader.subs(m,s*(2*s-1)/(2*s+3))) == -2*s*(s-1)*(2*s-3)**3/(2*s+3)**2
assert (2*s*s-s).subs(s,-S.Rational(3,2)) == 6
assert equal_roles(C1*(w-Y)*H.subs(Y,v)+C2*(v-Y)*H.subs(Y,w),-(v-w)*v*w*G)
print("augmented seventh determinant: affine clock, nonzero leader")
