#!/usr/bin/env python3
"""Exact rational resultant reconstruction and degree-preserved mod-19 receipt."""
import sympy as s

X,u,a = s.symbols("X u a")
def D(x):
    return 132*x**5-330*x**4+300*x**3-120*x**2+20*x-1
def E(x):
    return 42*x**4-84*x**3+56*x**2-14*x+1
def prim(f,*xs):
    return s.Poly(f,*xs).clear_denoms()[1].primitive()[1].as_expr()
def modpoly(f,x,p):
    return s.Poly(f,x,modulus=p)

f11 = modpoly(E(X),X,11)
g11 = modpoly(16*E(X-s.Rational(1,2)),X,11)
assert f11.degree()==g11.degree()==4
assert modpoly(-3*X-3,X,11)*f11 + modpoly(5*X+4,X,11)*g11 == 1
f13,g13 = modpoly(D(X),X,13),modpoly(E(X),X,13)
assert (f13.degree(),g13.degree())==(5,4)
assert modpoly(-3-4*X+4*X**2+6*X**3,X,13)*f13 + \
       modpoly(-2+2*X-6*X**2-5*X**3-4*X**4,X,13)*g13 == 1

Q,qrem = s.div(s.expand(D(X)*E(u)-D(u)*E(X)), X-u, X)
assert qrem==0 and s.degree(Q,X)==4
P = X**2-a*X+2*a*u/3-u**2/2
W,R = s.div(Q,P,X)
A = prim(R.coeff(X,0),a,u)
B = prim(R.coeff(X,1),a,u)
W = prim(W,X,a,u)
C = prim(s.expand(s.Rational(1,4)*(1-X)**2+s.Rational(1,3)*(a-2)*(1-X)+
                   s.Rational(1,2)*(1-a+2*a*u/3-u**2/2)),X,a,u)
G = s.resultant(W,C,X)
AB = s.resultant(A,B,a)
h,r = s.div(AB,-3993*E(u)**3,u)
assert r==0 and s.degree(h,u)==24
AG = s.Poly(s.resultant(A,G,a),u)
content,j = AG.primitive()
assert content==2732361984 and j.degree()==56
hm = modpoly(h,u,19)
jm = modpoly(j.as_expr(),u,19)
hcoeff = [-9,5,-3,4,7,-2,3,1,-8,-8,-8,0,-2,5,4,-9,-5,6,-9,-1,6,-3,3,1,4]
jcoeff = [3,-5,-5,-4,7,2,6,-7,7,-8,3,6,3,0,1,0,9,-1,8,7,0,-4,3,5,7,-5,3,-9,-6,4,
          0,-9,-5,8,4,-5,-1,-9,1,9,7,6,3,-1,-3,-3,-1,-1,-4,8,8,-9,-9,-5,-4,-7,-5]
assert list(reversed(hm.all_coeffs()))==hcoeff and list(reversed(jm.all_coeffs()))==jcoeff
assert (hm.degree(),jm.degree(),hm.LC(),jm.LC())==(24,56,4,-5)
hh = [2,4,7,6,-6,-9,-3,0,3,-6,3,-5,0,-8,5,-6,0,1,8,-5,-1,1,2,-6,8,0,4,-6,-7,-6,-3,
      8,-2,8,-2,-1,-9,9,-7,-7,7,9,-6,8,0,-2,3,8,8,0,4,-8,5,8,3,1]
jj = [0,-4,-3,-4,9,-2,5,1,6,-5,-2,1,-1,4,-4,-1,3,-5,-4,0,-3,2,3,-3]
assert s.Poly.from_list(hh[::-1],u,modulus=19)*hm + s.Poly.from_list(jj[::-1],u,modulus=19)*jm == 1
print("PASS: fixed shifts, exact simple-pole pencil projections, and preserved degree Bezout mod19")
