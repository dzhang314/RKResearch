#!/usr/bin/env python3
import sympy as S, flint as F
t,z,y,x=S.symbols("t z y x")
def same(a,b,label):
    if S.cancel(a-b)!=0: raise SystemExit("FAIL "+label)
def rat(a):return S.factor(S.cancel(a))
F0=lambda x:x*(132*x**5-330*x**4+300*x**3-120*x*x+20*x-1)
q=lambda z:3*z*z-15*z+20
T=lambda z:z**3*q(z)
f=lambda z:z*z*(2-z)
k=lambda z:z*z*(z-1)*(3*z-7)/3
R=lambda x:-x*((z-4)*x*x+6*x-2*z)/(z-2)
A=(3*z*z-4*z-8)*y*y+(-9*z**3+29*z*z-28*z+20)*y+18*z**3-66*z*z+60*z
E=S.Poly(S.expand(16*F0(t*z)-T(z)*F0(2*t)),z).exquo(S.Poly(t*z*(z-2),z)).as_expr().expand()
Ast=2*y**3-3*y*y*z-9*y*y+15*y*z+10*y-20*z
Bst=2*y*z-5*y-3*z*z+11*z-10
G1=S.Poly(S.expand(y**3*Ast*q(z)*F0(2*t)-16*z*Bst*F0(t*y)),y).exquo(S.Poly(t*y*(y-2),y))
same(G1.eval(z), (z**3-6*z*z+10*z)*E,"pair echo remainder")
G=S.Poly(G1.as_expr()-(z**3-6*z*z+10*z)*E,y).exquo(S.Poly(y-z,y)).as_expr().expand()
M1=F0(t); M2=-F0(2*t)/4
# Replace F(t z) by the earned echo multiple.
Mz=rat((T(z)*F0(2*t)/16+S.Rational(3,4)*F0(2*t)*k(z))/f(z))
Mlead=-132*t**6*(z-2)/(z-4)
m=M1*(y-2)*(y-z)/(z-1)+M2*(y-1)*(y-z)/(2-z)+Mz*(y-1)*(y-2)/((z-1)*(z-2))+Mlead*(y-1)*(y-2)*(y-z)
same(m.subs(y,1),M1,"m at 1");same(m.subs(y,2),M2,"m at 2");same(m.subs(y,z),Mz,"m at z")
W=rat((15*(y-z)*(y-2)*(R(y)-f(y))-(3*y*y+3*y-14)*R(y)-T(y))/12)
H0=rat(F0(t*y)-R(y)*m+S.Rational(3,4)*F0(2*t)*W)
def check(ok,label):
    if not ok: raise SystemExit("FAIL "+label)

Hnum,Hden=S.fraction(H0)
same(Hden,8*(z-4)*(z-2)*(z-1),"raw equation known denominator")
H=S.Poly(Hnum,t,z,y).exquo(S.Poly(t*y*(y-1)*(y-2),t,z,y)).as_expr()
def pp(a):return S.Poly(a,t,z,y).clear_denoms()[1].primitive()[1]
CZ=F.fmpz_mpoly_ctx.get(["t","z","y"])
def zz(P):return CZ.from_dict({tuple(k):int(v) for k,v in pp(P).terms()})
A,E,G,H=map(zz,[A,E,G,H])
check([P.degrees() for P in [A,E,G,H]]==[(0,3,2),(5,4,0),(5,6,4),(5,4,2)],"exact gate degrees")
print("exact characteristic-zero gates A,E,G,H; degrees in (t,z,y): (0,3,2), (5,4,0), (5,6,4), (5,4,2)")
BG,RG=divmod(A.resultant(G,"y"),zz(z)**2)
BH,RH=divmod(A.resultant(H,"y"),zz(z-2))
check(not RG and not RH and BG.degrees()==(10,18,0) and BH.degrees()==(10,13,0),"only earned z-factor saturation")
Pg=E.resultant(BG,"z")
Ph=E.resultant(BH,"z")
check(Pg.degrees()==(125,0,0) and Ph.degrees()==(95,0,0),"exact integer projection degrees")
def u(P):
    vals=P.to_dict()
    check(all(j==k==0 for i,j,k in vals),"univariate support")
    return F.fmpz_poly([vals.get((j,0,0),0) for j in range(P.degrees()[0]+1)])
T0=F0(x).diff(x).subs(x,2*t)
common=u(Pg).gcd(u(Ph))
guard=u(zz(t**12*T0))
check(common.degree()==17 and common*guard[17]==guard*common[17],"exact gcd has only t or critical points")
D=zz(T0)
print("exact degree-125 and degree-95 projections; common polynomial is t^12 Fprime(2t) up to a nonzero scalar")
E2,Erem=divmod(E-4*D,zz(z-2))
check(not Erem,"exact affine deflation at z=2")
Q2=E2.resultant(BG,"z")
Q3=E2.resultant(BH,"z")
check(E2.degrees()==(5,3,0) and Q2.degrees()==(120,0,0) and Q3.degrees()==(95,0,0),"deflated characteristic-zero projection degrees")
check(u(D).gcd(u(Q2)).degree()==u(D).gcd(u(Q3)).degree()==0,"no critical t survives away from z=2")
print("deflated projection degrees 120 and 95; both coprime to the critical quintic Fprime(2t)")
