#!/usr/bin/env python3
"""Uniform affine third shape, one true moving scalar helper equation."""
from math import prod
from sympy import Poly, QQ, Rational as R, cancel, fraction, integrate, symbols

Y,K,E=symbols("Y K E")
def cs(q):return cancel(q)
def ev(f,x):return f.subs(Y,x)
def J(f):return sum(t*Y**(k[0]+1)/(k[0]+1)for k,t in Poly(f,Y).terms())
def li(a,b,v,w):return v+(w-v)*(Y-a)/(b-a)
def ft(xs,h):return sum(v*prod((Y-b)/(a-b)for b in xs if b!=a)for a,v in zip(xs,h))

d=K*K-4*K+1
y=-K*(K+1)/d
h=K**3*(2-K)/(2*K-1)
H=-K**3*(K+1)**2*(2-K)*(5*K*K-14*K+5)/d**4
M=Y*(Y-1)*(Y-K)*(Y-y)
p=cs(ft([0,1,K,y],[0,1,h,H]))
V=cs(li(1,K,ev(J(p),1),ev(J(p),K)/h))
A=cs(li(1,K,-ev(J(M),1),-ev(J(M),K)/h))
assert not cs(ev(J(p),y)-H*ev(V,y))
assert not cs(ev(J(M),y)+H*ev(A,y))
print("Original first-three affine read identities hold for the true rational trap-locked moving shape.")

a,b=symbols("a b")
P=sum(s*Y**i for i,s in enumerate(symbols("p1:5"),1))
S=a*Y+b
assert not cs(J(S*P)-S*J(P)+a*J(J(P)))
print("Exact dependency (1+S') B2=S^2+lambda B1 uses the original scalar and shifted-H helper compositions.")

# Local anchor in the physical shape, not the first proper scaled units.
r,u=R(1,2),R(1,6)
p=p.subs(K,R(1,3)).subs(Y,Y/r)*R(-1,144)
M=Y*(Y-1)*(Y-r)*(Y-u)
H0,R0=ev(p,u),ev(p,1)
K0=cs(li(r,u,-ev(J(M),r)/ev(p,r),-ev(J(M),u)/H0))
V0=cs(li(r,u,ev(J(p),r)/ev(p,r),ev(J(p),u)/H0))
P=p+E*M
S=cs(V0-E*K0)
G=Poly(cs((J(P)-P*S)/M),Y)
z=cs(-G.nth(0)/G.nth(1))
w=cs(-ev(S,0)/S.diff(Y))
assert not cs(z-(E-1)*(27*E-35)/(8*E*(3*E-5)))
assert not cs(w-(27*E-35)/(4*(6*E-5)))
hz=cs(ev(P,z))
A1=ft([u,1,z],[ev(J((Y-z)*M),t)/h for t,h in [(u,H0),(1,R0),(z,hz)]])
B=cs(ev(A1,w))
q=3726*E**5-29673*E**4+100116*E**3-172890*E**2+152950*E-55125
den=80*E*(3*E-5)*(6*E-5)**2*(1863*E**4-9396*E**3+20178*E**2-20580*E+8575)
assert not cs(den*B-(3*E+10)*(27*E-35)*q)
assert not cs(1+S.diff(Y)-2*(3*E+10)/25)
F=Poly(q,E,domain=QQ)
assert F.is_irreducible and F.count_roots(R("1.15429"),R("1.15430"))==1
for p in [den,(3*E+10)*(27*E-35),F.diff().as_expr()]:
    assert F.gcd(Poly(p,E,domain=QQ)).is_one
print("The actual live separated quintic point has nonzero excess derivative and nonzero 1+S'.")
print("One actual moving head parameter is earned near the positive grade-nine-flat fixture.")
