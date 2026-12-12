#!/usr/bin/env python3
import sympy as S, flint as F
t,z,y,x=S.symbols("t z y x")
def same(a,b,label):
    if S.cancel(a-b)!=0: raise SystemExit("FAIL "+label)
def rat(a):return S.factor(S.cancel(a))
F0=lambda x:132*x**5-330*x**4+300*x**3-120*x*x+20*x-1
q=lambda z:3*z*z-15*z+20
T=lambda z:z**3*q(z)
f=lambda z:z*z*(2-z)
k=lambda z:z*z*(z-1)*(3*z-7)/3
R=lambda x:-x*((z-4)*x*x+6*x-2*z)/(z-2)
A=(3*z*z-4*z-8)*y*y+(-9*z**3+29*z*z-28*z+20)*y+18*z**3-66*z*z+60*z
E=S.Poly(S.expand(16*F0(t*z)-T(z)*F0(2*t)),z).exquo(S.Poly(z-2,z)).as_expr().expand()
Ast=2*y**3-3*y*y*z-9*y*y+15*y*z+10*y-20*z
Bst=2*y*z-5*y-3*z*z+11*z-10
G1=S.Poly(S.expand(y**3*Ast*q(z)*F0(2*t)-16*z*Bst*F0(t*y)),y).exquo(S.Poly(y-2,y))
same(G1.eval(z), (z**3-6*z*z+10*z)*E,"pair echo remainder")
G=S.Poly(G1.as_expr()-(z**3-6*z*z+10*z)*E,y).exquo(S.Poly(y-z,y)).as_expr().expand()
M1=F0(t); M2=-F0(2*t)/4
# Replace F(t z) by the earned echo multiple.
Mz=rat((T(z)*F0(2*t)/16+S.Rational(3,4)*F0(2*t)*k(z))/f(z))
Mlead=0
m=M1*(y-2)*(y-z)/(z-1)+M2*(y-1)*(y-z)/(2-z)+Mz*(y-1)*(y-2)/((z-1)*(z-2))+Mlead*(y-1)*(y-2)*(y-z)
same(m.subs(y,1),M1,"m at 1");same(m.subs(y,2),M2,"m at 2");same(m.subs(y,z),Mz,"m at z")
W=rat((15*(y-z)*(y-2)*(R(y)-f(y))-(3*y*y+3*y-14)*R(y)-T(y))/12)
H0=rat(F0(t*y)-R(y)*m+S.Rational(3,4)*F0(2*t)*W)

Hnum,Hden=S.fraction(H0)
same(Hden,16*(z-2)*(z-1),"actual origin raw denominator")
H=S.Poly(Hnum,t,z,y).exquo(S.Poly((y-1)*(y-2),t,z,y)).as_expr()
def pp(a):return S.Poly(a,t,z,y).clear_denoms()[1].primitive()[1]
cz=F.fmpz_mpoly_ctx.get(["t","z","y"])
def zz(a):return cz.from_dict({tuple(k):int(v) for k,v in pp(a).terms()})
A,E,G,H=map(zz,[A,E,G,H])
BG=A.resultant(G,"y"); BH=A.resultant(H,"y")
zt=cz.gen(1)
BG,rg=divmod(BG,zt**2); BH,rh=divmod(BH,(zt-2)**2)
assert not rg and not rh
assert BG.degrees()==(10,18,0) and BH.degrees()==(10,12,0)
Pg=E.resultant(BG,"z");Ph=E.resultant(BH,"z")
def u(a):
 d=a.to_dict()
 return F.fmpz_poly([d.get((j,0,0),0)for j in range(a.degrees()[0]+1)])
g=u(Pg).gcd(u(Ph))
assert (Pg.degrees()[0],Ph.degrees()[0])==(120,85)

JD=zz(S.diff(F0(x),x).subs(x,2*t))
infty=cz.from_dict({(a,0,c):w for(a,b,c),w in E.to_dict().items() if b==E.degrees()[1]})
E2,Es=divmod(E,zt-2)
assert Es==320*cz.gen(0)*JD
wanted=F.fmpz_poly([0,1])*u(JD)*u(infty)
assert g.degree()==10 and g*wanted[10]==wanted*g[10]
print("exact projections of degrees 120 and 85; only t, derivative and infinity factors remain")
PSC=E2.resultant(BG,"z")
assert PSC.degrees()[0]==120 and u(PSC).gcd(u(JD)).degree()==0
print("exact z=2 deflation excludes all derivative roots")
CQ=F.fmpq_mpoly_ctx.get(["t","z","y"])
def qq(A):return CQ.from_dict(A.to_dict())
def prim(A):
 d=F.fmpz(1)
 for v in A.to_dict().values():d=d.lcm(v.denom())
 return cz.from_dict({k:(v*d).numer()for k,v in A.to_dict().items()})
def rd(A):return prim(qq(A)%qq(infty))
ER,BR,HR=map(rd,[E,BG,BH])
P4=rd(ER.resultant(BR,"z"));P5=rd(ER.resultant(HR,"z"))
assert (ER.degrees(),BR.degrees(),HR.degrees())==((4,3,0),(4,16,0),(4,11,0))
assert P4.degrees()==P5.degrees()==(4,0,0)
assert u(infty).gcd(u(P4)).degree()==u(infty).gcd(u(P5)).degree()==0
print("exact infinity deflation excludes all leading-coefficient roots")
