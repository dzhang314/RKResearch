"""Exact original two-horizon zero word, second-live rank and scalar chords."""
from math import comb
from itertools import combinations
import sympy as s
F=s.Rational
Y,r,a,b,l,t=s.symbols('Y r a b ell t')
Ip=lambda g,u:s.integrate(g,(Y,0,u))
def eq(f):
    assert s.factor(f)==0
def J(n):
    return sum(F((-1)**(n-j)*comb(n,j)*comb(n+j+1,n),comb(2*n+1,n))*Y**j for j in range(n+1))
J5,J6=J(5),J(6)
for n,p in ((5,J5),(6,J6)):
    assert all(Ip(Y**(j+1)*p,1)==0 for j in range(n))
def chord(a):
    return s.Poly(s.cancel((J5*J6.subs(Y,a*Y)-J6*J5.subs(Y,a*Y))/Y),Y,domain='QQ')
C=chord(F(3,2))
assert C.degree()==10 and len(C.factor_list()[1])==1
assert all(chord(a).degree()==10 and s.gcd(C,chord(a)).degree()==0 for a in [F(2,3),F(15,11)])
G=(Y-1)*(Y-F(1,2))*(Y**4-2*Y**3+F(14,11)*Y**2-F(3,11)*Y+F(1,66))
assert s.gcd(s.Poly(G,Y),s.Poly(G.subs(Y,3*Y/2),Y)).degree()==0
print('literal degree-ten scalar chords: 2r/3 impossible for old rough donor; 15r/11 impossible; primal zero invalid')
# Literal zero nominal cubic: 2YLY-Y^3 = 2 C e in old physical data.
m=3*r/2
P=Y*(Y-r)
B=P*(Y-m)
eq(Ip(P,m))
g=r*r*(3*b-2*r)/(6*a*(b-a))
h=r*r*(2*r-3*a)/(6*b*(b-a))
ea=-a*a/2
eb=-g*ea/h
coef=(2*(a-b)*ea*eb)/(P.subs(Y,a)*eb-P.subs(Y,b)*ea)
eq(coef*Ip(P,r)+g*a*a*(a-b))
eq(12*Ip(B,Y)/Y**2-(3*Y*Y-10*r*Y+9*r*r))
eq(3*Y*Y-10*r*Y+9*r*r-3*(Y-5*r/3)**2-2*r*r/3)
print('actual old r-only next primitive of the zero-cubic word = -g*a^2*(a-b); B primitive has no nonzero real zero')
# Quartic data necessarily have the displayed first observed row and original second projection.
cc=-l*l*(9*l*l-20*l+12)
E=lambda u:s.Matrix([[u**j for j in range(1,5)]])
I=lambda u:s.Matrix([[u**(j+1)/F(j+1)for j in range(1,5)]])
M=s.Matrix.vstack(E(l)+cc*E(s.S.One),(1-t)*I(l)-cc*(t-l)*I(s.S.One),I(t))
z=l**3*t**2*(t-l)*(l-1)**2*(t-1)
P0=s.cancel(8*M[:,[0,1,2]].det()/z)
P1=s.cancel(30*M[:,[0,1,3]].det()/z)
P3=s.cancel(5*M[:,[1,2,3]].det()/(z*l*t))
U=s.resultant(P0,P1,t)
V=s.resultant(P0,P3,t)
eq(U-4*l*(l-1)*(3*l-2)*(9*l-11)*(9*l*l-20*l+12)*(27*l**3-60*l*l+27*l+8))
eq(V-(l-1)*(3*l-4)*(3*l-2)*(9*l*l-20*l+12))
eq(s.gcd(U,V,l)-(l-1)*(3*l-2)*(9*l*l-20*l+12))
eq(P3.subs(l,F(2,3))-(11*t-10)/3)
q=Y*(Y-l)*(Y-t)
eq(Ip(q,l)*Ip(Y*q,t)-Ip(q,t)*Ip(Y*q,l)+l**3*t**3*(t-l)**3/120)
print('true second-quartic determinants force normalized first 2/3 and second 10/11; signed origin-second determinant audited')
