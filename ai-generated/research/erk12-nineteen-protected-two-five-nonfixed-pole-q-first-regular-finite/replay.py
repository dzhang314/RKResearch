#!/usr/bin/env python3
"""Characteristic-zero finite projection certificate; no factor search in the final variable."""
from functools import reduce
from math import gcd
import sympy as s
import flint

z,r,t,x,Y=s.symbols("z r t x Y")
P=3*z*z-15*z+20
S5=lambda X:-(X*(z-2)**2+z*z-7*z+12)/P
La=lambda X:5*S5(X)+3+z
D=lambda X:(r+La(X))/5
K=lambda X:X*(X-2)*(X-z)
Er=lambda X:(X-1)*K(X)
E=lambda X:(X-r)*Er(X)
J=lambda p:s.integrate(s.expand(p),Y)
Br=J(Er(Y))
B1=J(Y*Er(Y))
Bstar=B1+La(Y)*Br
Q=s.factor(12*P*Bstar/(Y**2*(Y-2)*(Y-z)))
Mr=s.factor(-Bstar.subs(Y,r)/D(r))
C=s.factor(K(r)**2/(2*Mr))
V=s.factor(r+r*(r-1)*(2*z+1-3*r-5*C))
tau=s.factor(V*(r-2)*(r-z)/Mr)
A0=s.factor(-(C-(x-r)*tau)*Q.subs(Y,x)-6*P*D(x)*(x-2)*(x-z))
A=s.factor(A0/(x-r))
a2,a_den=s.fraction(A)
a2=s.Poly(a2,z,r,x).primitive()[1].as_expr()
assert (s.degree(a2,z),s.degree(a2,r),s.degree(a2,x))==(8,4,2)
assert not a_den.has(x)
assert s.cancel(A0.subs(x,r))==0

D5=lambda v:132*v**5-330*v**4+300*v**3-120*v*v+20*v-1
marker1=s.factor(8*D5(z*t)-z*z*(z-1)*P*D5(2*t))
marker2=s.factor(r*D(r)*D5(r*t)-s.Rational(3,2)*(r-1)*J(E(Y)).subs(Y,r)*D5(2*t))
f1=next(f for f,m in s.factor_list(s.fraction(marker1)[0])[1] if s.degree(f,t)>0)
f2=next(f for f,m in s.factor_list(s.fraction(marker2)[0])[1] if s.degree(f,t)>0)
assert s.cancel(marker1-f1*(2-z))==0
assert s.cancel(marker2+f2*r*(r-2)/(40*P))==0
St=s.resultant(f1,f2,t)
M20=next(f for f,m in s.factor_list(St)[1] if s.degree(f,r)==20)
assert not s.cancel(St/((z-r)**5*M20)).free_symbols
assert (s.degree(M20,z),s.degree(M20,r))==(30,20)
assert (s.degree(f1,t),s.degree(f2,t),s.degree(f2,r))==(5,5,5)

Zold=x*D(x)*D5(t*x)-s.Rational(3,2)*(x-1)*J(E(Y)).subs(Y,x)*D5(2*t)
Z=s.cancel(120*P*Zold/x)
Zq=s.div(Z,(x-2)*(x-z)*(x-r),x)[0]
assert tuple(s.degree(Zq,v) for v in (z,r,x,t))==(5,3,3,5)
assert s.cancel(s.diff(Zold,x).subs(x,0)+D(0))==0
assert s.cancel(Zold.subs(x,1)-D(1)*D5(t))==0
assert s.cancel(D(1).subs(r,1)-z*(3*z*z-13*z+15)/(5*P))==0
assert s.discriminant(3*z*z-13*z+15,z)==-11

# This is the exact padded index-one subresultant of the two quintics.
subs=s.subresultants(f1,f2,t)
S1=subs[-2]
assert s.degree(S1,t)==1 and s.degree(subs[-1],t)==0
hl=s.cancel(S1/(r*r*z**3*(z-r)**4))
assert s.fraction(hl)[1]==1
H1=s.Poly(hl,z,r,t).primitive()[1].as_expr()
assert tuple(s.degree(H1,v) for v in (z,r,t))==(21,14,1)

ctx=flint.fmpz_mpoly_ctx.get(("z","r","t","x"),"lex")
def fp(f):
    return ctx.from_dict({m:int(c) for m,c in s.Poly(f,z,r,t,x).terms()})

rx=fp(a2).resultant(fp(Zq),"x")
rx_data=rx.to_dict()
content=reduce(gcd,(abs(int(c)) for c in rx_data.values()))
R3=ctx.from_dict({m:int(c)//content for m,c in rx_data.items()})
assert R3.degrees()==(34,18,10,0)
H2=R3.resultant(fp(H1),"t")
assert H2.degrees()==(244,158,0,0)
assert H2.gcd(fp(M20)).degrees()==(0,0,0,0)
print("exact degrees R3 34/18/10, H1 21/14/1, H2 244/158; gcd with M20 is 1")
