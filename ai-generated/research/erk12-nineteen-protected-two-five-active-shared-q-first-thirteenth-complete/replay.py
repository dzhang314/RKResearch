import sympy as s
z,r,X=s.symbols('z r X')
P=3*z*z-15*z+20
S5=lambda v:-(v*(z-2)**2+z*z-7*z+12)/P
D=lambda v:S5(v)+(3+z+r)/5
K=X*(X-2)*(X-z)
Q=-2*(3*z*z-9*z+4)*X*X+(9*z**3-21*z*z-8*z+20)*X-18*z**3+66*z*z-60*z
Bstar=lambda x:(x*x*(x-2)*(x-z)*Q.subs(X,x)/(12*P))
Mr=s.factor(-Bstar(r)/D(r))
C=s.factor(K.subs(X,r)**2/(2*Mr))
V=s.factor(r+r*(r-1)*(2*z+1-3*r-5*C))
tau=s.factor(V*(r-2)*(r-z)/Mr)
A0=-(C-tau*(X-r))*Q-6*P*D(X)*(X-2)*(X-z)
J0=-D(X)*(s.diff(K,X)+5*C*(X-1))+tau*X*Q/(12*P)+5*tau*D(X)*(X-r)*(X-1)
A=s.Poly(s.cancel(A0/(X-r)),X)
B=s.Poly(s.cancel(J0/(X-r)),X)
H=s.Poly(D(X)*(X-1),X)

delta=s.factor((B.nth(2)-(B.eval(1)/A.eval(1))*A.nth(2))/H.nth(2))
# Rational (1) from the genuine common two-root charge.
print('delta factor',[(s.degree(f,z),s.degree(f,r),m) for f,m in s.factor_list(s.fraction(delta)[0])[1]],[(s.degree(f,z),s.degree(f,r),m) for f,m in s.factor_list(s.fraction(delta)[1])[1]],flush=True)
Er=(X-1)*K
E=(X-r)*Er
pp=s.Poly(-K*s.diff(K,X)-5*C*Er+5*tau*s.integrate(Er,X)+(5*tau-delta)*E,X)
cc=[s.factor(pp.nth(i)) for i in range(1,6)]
for g in cc:
 n,d=s.fraction(g)
 print('p coeff',s.degree(n,z),s.degree(n,r),s.degree(d,z),s.degree(d,r),flush=True)


# All five fixed roots at once: one exact cubic and two independent exact quartics.
d=s.lcm_list([s.fraction(g)[1] for g in cc],z,r)
cp=[s.cancel(v*d) for v in cc]
Mab=s.Matrix([[f.nth(i) for i in range(3)] for f in (A,B,H)])
nd=s.fraction(s.factor(Mab.det()))[0]
ff=s.factor_list(nd)[1]
assert sorted((s.degree(f,z),s.degree(f,r),m) for f,m in ff)==[(8,2,1),(11,7,1)]
G2=next(f for f,m in ff if s.degree(f,r)==2)
S7=next(f for f,m in ff if s.degree(f,r)==7)
rootD=s.solve(D(X),X)[0]
assert s.cancel(G2/s.fraction(s.factor(Q.subs(X,rootD)))[0]).is_Rational
assert s.cancel(A0.subs(X,r))==s.cancel(J0.subs(X,r))==0
import flint
c=flint.fmpz_mpoly_ctx.get(("z","r"),"lex")
f=lambda p:c.from_dict({m:int(k) for m,k in s.Poly(p,z,r,domain=s.ZZ).terms()})
ss=f(S7)
a,b,g,h,j=map(f,cp)
def shape(a,b,c,d,f):
 return [
  -991*a*c*f+331*a*d*d+261*b*b*f-62*b*c*d+11*c**3,
  -420*a*a*f*f+35*a*b*d*f+77*a*c*c*f-27*a*c*d*d-22*b*b*c*f+7*b*b*d*d,
  -262164*a*a*f*f+47971*a*b*d*f-231*a*c*c*f-3872*a*c*d*d-3212*b*b*c*f+308*b*c*c*d,
 ]
tests=shape(a,b,g,h,j)
e,Y=s.symbols("e Y")
d5=lambda v:132*v**5-330*v**4+300*v**3-120*v*v+20*v-1
assert s.Poly(d5(e),e).count_roots(0,1)==5
assert s.gcd(s.Poly(d5(e),e),s.Poly(s.diff(d5(e),e),e)).degree()==0
D4=s.Poly(s.cancel((d5(Y)-d5(e))/(Y-e)),Y)
assert D4.degree()==4
assert all(s.rem(v,d5(e),e)==0 for v in shape(*[D4.nth(i) for i in range(5)]))
RR=[]
from functools import reduce
from math import gcd
for n in tests:
 cont=reduce(gcd,(abs(int(v)) for v in n.to_dict().values()))
 n=c.from_dict({k:int(v)//cont for k,v in n.to_dict().items()})
 print("all-fixed invariant degrees",n.degrees(),flush=True)
 RR.append(ss.resultant(n,"r"))
 print("all-fixed projection degrees",RR[-1].degrees(),flush=True)
assert [p.degrees()[0] for p in RR]==[573,762,763]

from functools import reduce
GD=reduce(lambda a,b:a.gcd(b),RR)
FS=GD.factor()[1]
assert sorted((k.degrees()[0],m) for k,m in FS)==[
 (1,3),(1,4),(1,6),(1,18),(1,36),(1,88),(1,120),
 (2,2),(2,6),(2,30),(2,36),(3,18),(4,3),(10,3)]
seen=[]
no_real=[]
z_guards=[]
# Use the unsimplified physical nonzero factors, not incidence at one embedding.
guard_parts=[r,r-1,r-2,r-z,Q.subs(X,r),s.fraction(s.factor(D(r)))[0],
             s.fraction(s.factor(tau))[0],s.fraction(s.factor(A.eval(1)))[0]]+cp
guards=list(map(f,guard_parts))
for poly,m in FS:
 gf=s.Poly.from_dict({int(ij[0]):int(cc) for ij,cc in poly.to_dict().items()},z,domain=s.QQ)
 if gf.degree()<=0 or gf.count_roots(-s.oo,s.oo)==0:
  no_real.append(gf.degree())
  print("nonreal z factor",gf.degree(),flush=True)
  continue
 if gf.monic() in [s.Poly(Z,z,domain=s.QQ) for Z in (z,z-1,z-2)]:
  z_guards.append(gf.monic().as_expr())
  continue
 if gf.degree()==1:
  FF=s.QQ
  z0=-gf.rep.to_list()[1]/gf.rep.to_list()[0]
 else:
  assert gf.is_irreducible
  FF=s.QQ.algebraic_field(s.CRootOf(gf,0))
  z0=FF.unit
 def obs(f):
  coeff=[FF.zero]*(f.degrees()[1]+1)
  zp=[z0**j for j in range(f.degrees()[0]+1)]
  for (j,i),a in f.to_dict().items():
   coeff[i]+=FF.convert(int(a))*zp[j]
  return s.Poly.from_list(list(reversed(coeff)),r,domain=FF)
 G=obs(ss)
 for F0 in tests: G=G.gcd(obs(F0))
 GG=reduce(lambda a,b:(a*b).rem(G),(obs(v).rem(G) for v in guards),
           s.Poly(1,r,domain=FF))
 k=G.gcd(GG.pow(max(G.degree(),1))) if G.degree()>0 else G
 assert G.degree()==k.degree()
 seen.append((gf.degree(),G.degree()))
 print("all-fixed fibre",gf.as_expr(),G.degree(),k.degree(),flush=True)
assert sorted(no_real)==[2,2,10]
assert set(z_guards)=={z,z-1,z-2}
assert sorted(seen)==[(1,2),(1,2),(1,2),(1,3),(2,2),(2,3),(3,4),(4,0)]
print("all original real nonzero shared fixed roots excluded for physical later peer 13")
