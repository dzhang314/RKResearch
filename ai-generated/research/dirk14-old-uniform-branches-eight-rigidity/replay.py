#!/usr/bin/env python3
"""Uniform branch classification: exact normalized raw moment eliminations."""
import sympy as S

a,b,c=S.symbols("a b c")
Q=S.Rational
steps=[a,b,c]
L=[S.prod(y*y/(x*x-y*y)for y in steps if y!=x)for x in steps]
T=lambda k:1+6*(1-a)*(Q(1,k+1)-Q(1,2))
U,V,W=[[None,l,a*l]for l in L]
U += [L[0]*a**2,L[0]*a**3]
V += [3*b*V[2]-2*b*b*V[1]]
V += [3*b*V[3]-2*b*b*V[2]]
W += [S.cancel(T(3)-U[3]-V[3])]
W += [S.cancel(6*c*W[3]-11*c*c*W[2]+6*c**3*W[1])]
def num(x):
    return S.fraction(S.cancel(x))[0]
f3=num(a*a*U[3]+b*b*V[3]+c*c*W[3])
f4=num(a*a*U[4]+b*b*V[4]+c*c*W[4])
g4=num(U[4]+V[4]+W[4]-T(4))
B=a*(3*a-1)/(6*a*a-3*a+1)
C=a*(3*a-1)/(12*a*a-9*a+3)
assert S.expand(f3+c*c*((6*a*a-3*a+1)*b-a*(3*a-1)))==0
F4=num(f4.subs(b,B))
assert S.expand(F4-6*a**5*c**2*(3*a-1)**2*((12*a*a-9*a+3)*c-a*(3*a-1)))==0
G4=num(g4.subs({b:B,c:C}, simultaneous=True))
assert S.expand(G4+8*a**5*(a-1)*(3*a-2)**2*(3*a-1)*((3*a-1)**2+1))==0
assert S.discriminant(6*a*a-3*a+1,a)==-15
assert S.discriminant(12*a*a-9*a+3,a)==-63
assert [p.subs(a,Q(2,3))for p in (B,C)]==[Q(2,5),Q(2,7)]
print("The original marked branch equations force the two later steps, and the scalar quartic forces 2/3.")
