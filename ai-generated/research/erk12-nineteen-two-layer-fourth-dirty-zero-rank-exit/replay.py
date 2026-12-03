#!/usr/bin/env python3
"""Exact four-read rank and zero-fourth-dirty obstruction."""
import sympy as s
import flint
from functools import reduce
from math import gcd

z,t,X=s.symbols("z t X")
D=lambda v:132*v**5-330*v**4+300*v**3-120*v*v+20*v-1
P=3*z*z-15*z+20
L=3*z*z-9*z+4
Q=-2*L*X*X+(9*z**3-21*z*z-8*z+20)*X-18*z**3+66*z*z-60*z
H=X*(X-1)*(X-2)*(X-z)
B=s.integrate(H,(X,0,X))
B1=s.integrate(X*H,(X,0,X))
S5=-(X*(z-2)**2+z*z-7*z+12)/P
assert s.cancel(12*P*(B1+(5*S5+3+z)*B)-X**2*(X-2)*(X-z)*Q)==0
assert s.expand(Q.subs(X,0)+6*z*(z-2)*(3*z-5))==0
assert s.expand(Q.subs(X,2)+4*(z-2))==0

S0=z*z*P*(z-2)
L1=8*D(z*t)-z*z*P*D(2*t)
L0=S0*D(2*t)-2*L1
S=2*S0*D(t*X)+15*s.cancel(B/X)*(L0+X*L1)
sq,rr=s.div(S,(X-2)*(X-z),X)
assert s.expand(rr)==0
pr=s.Poly(sq,X).prem(s.Poly(Q,X))
def prim(expr):
    return s.Poly(expr,z,t).clear_denoms(convert=True)[1].primitive()[1]
R0,R1=(prim(pr.nth(k)) for k in (0,1))
assert R0.degree_list()==R1.degree_list()==(11,5)

Z=s.Dummy("Z")
JF=s.integrate(Z*D(Z),(Z,0,t*X))
div=s.Poly((X-2)*(X-z)*Q,X)
rows=[]
for col in (B,X*B,X**2*B,JF):
    pm=s.Poly(col,X).prem(div)
    rows.append([pm.nth(i) for i in range(4)])
det=prim(s.Matrix(rows).det(method="domain-ge"))
assert det.degree_list()==(35,7)
guard=prim(t**2*z**4*(z-2)**2*(3*z-5)**2*P**2*L**9)
rt=det.exquo(guard)
R2=prim(rt.as_expr())
assert R2.degree_list()==(5,5)

ctx=flint.fmpz_mpoly_ctx.get(("z","t"),"lex")
def fp(poly):
    return ctx.from_dict({m:int(c) for m,c in poly.terms()})
def pp(poly):
    co=reduce(gcd,(abs(int(c)) for c in poly.to_dict().values()))
    assert co>0
    return ctx.from_dict({m:int(c)//co for m,c in poly.to_dict().items()})
a,b,c=map(fp,(R0,R1,R2))
u,v=pp(a.resultant(b,"t")),pp(a.resultant(c,"t"))
assert u.degrees()==(95,0) and v.degrees()==(75,0)
g=pp(u.gcd(v))
want=fp(prim(z**15*(z-2)**5*P**5))
assert g==want or g==-want
print("zero fourth dirty: exact 95/75 resultants, gcd z^15(z-2)^5 P^5")
