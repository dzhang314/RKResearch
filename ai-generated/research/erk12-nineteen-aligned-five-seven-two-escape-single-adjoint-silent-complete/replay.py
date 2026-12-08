#!/usr/bin/env python3
"""Exact exceptional-row repair when an original forward dirty is g-silent."""
import sympy as s

x,y,z,V,D,G,S1,Sy,Sz=s.symbols("x y z V D G S1 Sy Sz")
# Case I: reverse clock h=1, first off-score y=2, exceptional x=y.
# Current dirty away from h: ordinary v, reverse d, and reverse g all zero.
a=s.Matrix([S1+y*Sy-x*x*V/2-D,
            S1+y*y*Sy-x**3*V/3-s.Rational(2,3)*(D-G)])
A=a.subs({x:y,V:0,D:0,G:0}).jacobian([S1,Sy])
assert s.factor(A.det())==y*(y-1)
assert A.det().subs(y,2)==2
assert a.subs({x:2,y:2,V:0,D:0,G:0,S1:0,Sy:0})==s.zeros(2,1)
R=(y-1)*y*y*(2*y-3)*Sy/4
assert R.subs(Sy,0)==0
print("I: dirty v=d_rev=g=0 forces S1=Sy=0 and R=0")

# Case III: earlier proportionality at h gives S1=-2*g, both off
# scores remain on y,z. Exceptional z=2*y != 0.
kappa=4*y/3-2
a=s.Matrix([-2*G+y*Sy+z*Sz-x*x*V/2-D,
            -2*G+y*y*Sy+z*z*Sz-x**3*V/3-s.Rational(2,3)*D-kappa*G])
A=a.subs({x:z,V:0,D:0,G:0}).jacobian([Sy,Sz])
assert s.factor(A.det())==-y*z*(y-z)
assert s.factor(A.det().subs(z,2*y))==2*y**3
assert a.subs({x:z,V:0,D:0,G:0,Sy:0,Sz:0})==s.zeros(2,1)
R=(z-y)*z*z*(2*z-3*y)*Sz/(4*y)
assert R.subs(Sz,0)==0
print("III: dirty v=d_rev=g=0 forces Sy=Sz=0 and R=0")

# Case II: at the h-clock x=1, all dirty rows satisfy d_rev=-v/2
# and g=0 by the ordinary product and forward uniform fit.
a=s.Matrix([S1+y*Sy-x*x*V/2-D,
            S1+y*y*Sy-x**3*V/3-s.Rational(2,3)*D-kappa*G])
A=a.subs({x:1,D:-V/2,G:0}).jacobian([S1,Sy])
assert s.factor(A.det())==y*(y-1)
assert A.det().subs(y,s.Rational(1,2))==-s.Rational(1,4)
assert a.subs({x:1,D:-V/2,G:0,S1:0,Sy:0})==s.zeros(2,1)
R=(1-y)*(2-3*y)/(4*y)*(S1+2*G)
assert R.subs({S1:0,G:0})==0
print("II: dirty d_rev=-v/2, g=0 forces S1=Sy=0 and R=0")
print("all three exact reverse exceptional dirty repairs certified")
