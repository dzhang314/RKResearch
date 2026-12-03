#!/usr/bin/env python3
"""Exact original active shared nonsilent ninth and tenth peer guards."""
import sympy as S
r,s,X,y=S.symbols('r s X y')
T=r**3*(6*r*r-15*r+10)
H=X*(X-1)*(X-r)
D=(2*X*X*r-4*X*X+3*X-r)/(4*(r-1))
M=S.interpolate([(0,0),(1,1),(r,T)],X)
Gamma=2*(12*r**3*s+6*r**3-36*r*r*s+3*r*r+23*r*s+r-10*s+1)/(r-1)
Ps=(H*D,H*(X-S.Rational(1,2))*(X-s),-M-Gamma*H*(X-S.Rational(1,2)))
J=lambda p:S.integrate(p,(X,0,y))
A=[]
for p in Ps:
 j=J(p)
 a=S.factor(j.subs(y,1)+(y-1)*(j.subs(y,r)/T-j.subs(y,1))/(r-1))
 A.append(a)

Q2=-18*r**3*s+18*r**3+6*r**2*s*s+29*r*r*s-33*r*r-4*r*s*s-14*r*s+15*r-4*s*s+5*s

Q0=6*r*r-15*r+10
G0=-6*r*r+4*r*s+11*r-5*s-5
BN=X*(X-S.Rational(1,2))*(X-1)*(X-r)*(X-s)
Ws=S.factor(-120*Q0*J(BN).subs(y,s)/(r*G0))

u=S.Rational(1,2)
num=lambda z:S.fraction(S.cancel(z))[0]
unitpoly=lambda z,v:S.Poly(z,v,domain=S.QQ).monic().as_expr()
same=lambda a,b,v:S.expand(unitpoly(a,v)-unitpoly(b,v))==0
q=6*r*r-15*r+10
a0_expected=(-r*(2*r-1)*(12*r*r-26*r+15)/(240*(r-1)*q),
              -(2*r-1)**2/(240*(r-1)),
              -r*(2*r-1)*(2*r*r-6*r+5)/(240*(r-1)*q))
pair_expected=(((8*s+1)/960,(2*s-1)/10),((2*s-1)/240,(s-3)/5),
               ((16*s-3)/1920,(4*s-7)/20))
for e,z,pair in zip((0,1,r),a0_expected,pair_expected):
 assert S.cancel(A[0].subs(y,e)-z)==0
 pair_actual=[S.factor(A[j].subs(y,e).subs(r,u)) for j in (1,2)]
 assert all(S.cancel(a-b)==0 for a,b in zip(pair_actual,pair))
 assert S.gcd(*(num(c) for c in pair_actual)) == 1
print('peer9: three real clock branches',flush=True)

svalues=(-r*(r-1)*(6*r-5)/q,1-r,r*(r-1)*(4*r-5)/q)
g_guards=(6*r*r-11*r+5,r-1,r-1)
g_final=(6*r*r-5*r,1,r)
for e,se,g0,gf in zip((0,1,r),svalues,g_guards,g_final):
 f=S.factor(A[1].subs(y,e))
 a,b=f.diff(s),f.subs(s,0)
 assert S.cancel(f-a*s-b)==0 and S.cancel(-b/a-se)==0
 assert S.cancel(a-S.Rational(1,120))==0
 rr=num(Q2.subs(s,se))
 assert same(S.gcd(rr,num(G0.subs(s,se))),g0,r)
 det=A[0].subs(y,e)*(Ps[2].subs(X,s)+Ws)-A[2].subs(y,e)*Ps[0].subs(X,s)
 assert same(S.gcd(rr,num(det.subs(s,se))),gf,r)
ne=num(A[1].subs(y,s))
pr=S.resultant(Q2,ne,s)
assert same(pr,r*r*(r-1)*(2*r-3)*(2*r-1)*(6*r-5)*(9*r*r-23*r+15),r)
for re,se in ((S.Rational(5,6),0),(S.Rational(3,2),2)):
 assert same(S.gcd(Q2.subs(r,re),ne.subs(r,re)),s-se,s)
a01=[S.factor(a.subs({r:S.Rational(3,2),s:2,y:2})) for a in A]
zz=[S.factor(p.subs({r:S.Rational(3,2),s:2,X:2}))+(2 if i==2 else 0)
    for i,p in enumerate(Ps)]
assert a01==[S.Rational(1,120),0,-S.Rational(2,3)]
assert zz==[S.Rational(1,4),0,10] and a01[0]*zz[2]-a01[2]*zz[0]==S.Rational(1,4)
print('peer10: all four generic clock branches including singular (3/2,2)',flush=True)

T3=18*r**3-34*r**2+14*r+3
assert S.Poly(T3,r).is_irreducible
for e in (0,1,r,u):
 pe=S.factor(A[1].subs({y:e,s:u}))
 n,d=S.fraction(pe)
 assert S.gcd(n,T3)==S.gcd(d,T3)==1
print('peer10: all four exceptional half-clock branches over the exact cubic',flush=True)
