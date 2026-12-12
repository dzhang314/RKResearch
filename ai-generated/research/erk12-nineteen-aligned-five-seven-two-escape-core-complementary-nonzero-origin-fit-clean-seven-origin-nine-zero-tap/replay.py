#!/usr/bin/env python3
# The literal clean7/raw8/origin9 zero-tap lemma.
import sympy as sp
S,x,r,h=sp.symbols("S x r h")
Q=sp.Rational
sig=[1,2,2,S,S];f=lambda x:x*x*(2-x)
V=[1,-4,0,f(S),0]
T=3*S*S-15*S+20
W=[0,0,-Q(4,3),S*S*(S-1)*(3*S-7)/3,-S**3*T/12]
base=lambda x,v:sp.Matrix([x,x*x,x**3,v,x**4+Q(1,5)*(x-1)*v])
rhs=lambda x,v:sp.Matrix([Q(1,2)*(x*x-v),Q(1,3)*(x**3-v),Q(1,4)*(x**4+(x-2)*v),(1-x)*v,Q(1,5)*(x**5+v*(x*x+x-3))])
M=sp.Matrix.hstack(*(base(a,b)for a,b in zip(sig,V)));Mi=M.inv()
wc=sp.Matrix([[(a-1)*b for a,b in zip(sig,V)]])*Mi
Wb=lambda a,b:sp.factor((wc*rhs(a,b))[0])
U=(x-1)*(x-2)*(x-S);U_r=U.subs(x,r)
R=x*((S-4)*x*x+6*x-2*S)/(2-S)+h*U
Rr=R.subs(x,r)
raw=[sp.S.One,sp.Integer(2),S]
def lag(zs,vs):return sp.factor(sum(v*sp.prod((x-b)/(a-b)for b in zs if b!=a)for a,v in zip(zs,vs)))
D=[];E=[];wdev=sp.factor((r-1)*Rr-(wc*base(r,Rr))[0])
assert wdev/U_r==-5*r or sp.cancel(wdev/U_r)==-5*r
for F,fr,model in [([a**5 for a in sig],r**5,x**6/6),([a*a*b for a,b in zip(sig,V)],r*r*Rr,sp.S.Zero),(W,Wb(r,Rr),sp.S.Zero)]:
 c=sp.Matrix([F])*Mi
 adv=lambda a,b:sp.factor((c*rhs(a,b))[0])
 L2=(adv(2,0)-model.subs(x,2))/W[2];LS=(adv(S,0)-model.subs(x,S))/W[4]
 L=sp.factor(((S-x)*L2+(x-2)*LS)/(S-2))
 G=sp.factor(adv(x,R)-model-Wb(x,R)*L)
 PF=lag(raw,[sp.cancel(G.subs(x,a)/R.subs(x,a))for a in raw])
 D0=sp.factor((G-R*PF)/U)
 A=sp.factor((D0*Rr-D0.subs(x,r)*R)/(x-r))
 B=sp.factor((fr-(c*base(r,Rr))[0]-wdev*L)/U_r)
 D.append(A);E.append(B)

xx=sp.S.Zero
dd=[sp.factor(v.subs(x,xx))for v in D]
ee=[sp.factor(v.subs(x,xx))for v in E]
from itertools import combinations
minor=[]
for i,j in combinations(range(3),2):
 F=sp.factor(sp.cancel(dd[i]*ee[j]-dd[j]*ee[i]).as_numer_denom()[0]/(S*h))
 minor.append(F)


# Work with the literal numerical origin as receiver, never divide by its clock.
d=3*S**3-15*S**2+24*S-4
Q0=3*S*S-13*S+18
n=2*S*Q0
chi=9*S**3-39*S**2+50*S-12
guard=(S-2)**8*r**6*(r-2)**4*(r-S)**4*chi*(d*r-n)
H=[sp.resultant(minor[i],minor[j],h) for i,j in combinations(range(3),2)]
G=sp.gcd_list(H)
assert G!=0 and sp.cancel(G/guard).is_Rational
assert sp.discriminant(Q0,S)<0 and sp.discriminant(T,S)<0
rd=n/d
out=[sp.factor(sp.fraction(sp.cancel(v.subs(r,rd)))[0]) for v in minor]
G=sp.gcd_list(out)
lin=next(v for v,m in sp.factor_list(G)[1]if sp.degree(v,h)==1)
assert sp.cancel(G/(S**2*(S-2)**2*lin)).is_Rational
oo=[sp.cancel(v/G)for v in out]
G2=sp.gcd_list([sp.resultant(oo[i],oo[j],h)for i,j in combinations(range(3),2)])
assert G2!=0 and sp.cancel(G2/(S*(S-2)**2*(S-1)*T*Q0**2*chi)).is_Rational
cf0,cf1=[sp.expand(lin).coeff(h,k) for k in range(2)]
assert sp.gcd(cf0,cf1)==1
hr=-cf0/cf1
vv=[sp.cancel(v.subs(r,rd).subs(h,hr))for v in dd+ee]
assert all(v==0 for v in vv[:3])
assert sp.cancel(sp.gcd_list([sp.fraction(v)[0]for v in vv[3:]])/(S**2*Q0)).is_Rational
print('Outside the exact exceptional cubic the origin-row minors force a zero adjacent tap.',flush=True)

assert sp.Poly(chi,S).is_irreducible
def mod(v):
 p,q=sp.cancel(v).as_numer_denom()
 assert sp.gcd(q,chi)==1
 return sp.rem(p*sp.invert(q,chi,S),chi,S)
P=[sp.rem(v,chi,S)for v in minor]
r0=18*S**2/17-63*S/17+sp.Rational(90,17)
h0=-27*S**2/32+153*S/16-sp.Rational(9,8)
L=sp.cancel((P[0]-P[1])/r**3)
assert sp.degree(L,r)==1 and sp.degree(L,h)==0
assert sp.gcd(sp.expand(L).coeff(r,1),chi)==1 and mod(L.subs(r,r0))==0
qr=[sp.rem(v.subs(r,r0),chi,S)for v in P]
assert sp.degree(qr[0],h)==1 and sp.gcd(sp.expand(qr[0]).coeff(h,1),chi)==1
assert all(mod(v.subs(h,h0))==0 for v in qr)
cv=[mod(v.subs({r:r0,h:h0}))for v in dd+ee]
assert cv[:3]==[0,0,0] and sp.gcd(sp.fraction(cv[3])[0],chi)==1
print('The exact cubic coefficient field has one recovered pair and also forces zero adjacent tap.',flush=True)
