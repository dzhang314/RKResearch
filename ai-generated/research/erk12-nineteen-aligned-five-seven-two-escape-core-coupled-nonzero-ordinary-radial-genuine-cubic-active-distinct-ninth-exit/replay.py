from sympy import Poly, QQ, Rational as Q, cancel, expand, rem, resultant, symbols
X=symbols('X')
xi,j,lam,pi=symbols('xi j l pi')
e=2+xi*j
U=7*e-3*j-16
gamma=20-8*e+3*j
Qold=X**2-e*X+j
Ash=(-10*e+Q(9,2)*j+20)*X**2+(25*e-Q(21,2)*j-52)*X-j
vcomp=lam*(X-2)+gamma/4
P=2*X*vcomp**2+Ash*vcomp+U*(X-1)*Qold
T=X**2-(2+xi*pi)*X+pi
rr=Poly(rem(P,T,X),X)
R0=rr.nth(0)
R1=cancel((rr.nth(1)+xi*R0)/(2*xi-1))
FA=-20*xi*j+9*j+4*lam+2
FB=8*xi*j-3*j+4*lam-4
FZ=-20*xi*j*lam+14*xi*j+9*j*lam-6*j+4*lam**2-4
assert expand(resultant(R0,R1,pi)-j*U*FA*FB*FZ/16)==0
la=(20*xi*j-9*j-2)/4
common=8*xi*j-3*j-6
assert expand(R1.subs(lam,la)-(pi-j)*common/4)==0
assert expand(R0.subs(lam,la)+(pi-j)*(xi*pi*common+j*(20*xi-9))/4)==0
assert expand(R1-(2*j*(lam-U)+pi*FZ)/2)==0
assert expand(FZ.subs(lam,U)-U*common)==0
assert cancel(R0.subs(lam,U).subs(j,6/(8*xi-3))+3*(20*xi-9)*((8*xi-3)*pi-6)/(2*(8*xi-3)**2))==0

C=j*(112*xi**2-90*xi+18)+18-44*xi
L=j*(15-36*xi)+12
assert expand(R1.subs(lam,gamma/4)-j*(C*pi+L)/4)==0


b=symbols('b')
f=X**2*(2-X); JJ=(X-1)*Qold
RR=f+2*X*(X-1)*(X-2-U)/U; qq=6*Qold.subs(X,2)*X/U
WW=(-X**3*(3*X**2-15*X+20)+(14-3*X**2-3*X)*(f+b))/12
assert cancel(U*((f+b)**2-(f+b)*RR-qq*WW)-(U*b*b+X*Ash*b+2*X**3*JJ))==0
assert gamma.subs({xi:Q(9,20),j:10})/4==-Q(1,2)
assert la.subs({xi:Q(9,20),j:10})==-Q(1,2) and U.subs({xi:Q(9,20),j:10})==-Q(1,2)
print('universal true active square forces zeta=gamma/4, including both anchor-exception leaves')


import sympy as s
from sympy import Rational as R, Poly
from flint import fmpz_mpoly_ctx, fmpz_poly
from hashlib import sha256
x,t,r=s.symbols('x t r')
f=lambda x:x*x*(2-x)
D5=lambda x:132*x**5-330*x**4+300*x**3-120*x**2+20*x-1
A=D5(2*t);B=D5(t);rho=(16*B-5*A)/(3*A)
H=lambda x:2+(3-40*t)*x-2*(4752*t**5-5280*t**4+1800*t**3-240*t**2+1)*x*x-528*t**5*x**3
def data(kap,j,xi):
 d=12*kap-3;d0=3*rho-12*kap
 gam=4-8*xi*j+3*j
 C=j*(112*xi**2-90*xi+18)+18-44*xi
 L=j*(15-36*xi)+12
 return d,d0,gam,C,L
def ppr(q,sy):return Poly(s.cancel(q).as_numer_denom()[0],*sy,domain=s.QQ).clear_denoms(convert=True)[1].primitive()[1]
def info(p):return sorted((g.degree(),m,str(g.as_expr()) if g.degree()<=6 else None)for g,m in p.factor_list()[1])
def norm2(r,k,j,xi,a,VV):
 d,d0,gm,C,L=data(k,j,xi)
 F=4*(d0+2*d)/a-gm*(1+r*(xi-1))
 G=L*(4*d/a-gm)-gm*r*C
 return F,G
# True degree-two harmonic polynomial, including a possibly constant D.
k2=176*t**5/A
b2=s.cancel(s.expand(H(x)-3*A*k2*f(x)).coeff(x,2))
j2=2/b2;xi2=20*t-R(3,2)-2/j2;a2=4*b2/A
d,d0,gm,C,L=data(k2,j2,xi2)
F2=ppr(4*(d0+2*d)/a2-gm*(1-xi2),[t])
G2=ppr(4*L*d+C*a2*gm,[t])
assert (F2.degree(),G2.degree())==(10,15) and F2.gcd(G2).degree()==0
print('true harmonic quadratic: exact degree 10/15 conditions relatively prime')
# Finite leftover 2. Parameter a proportional to the harmonic leader.
q2=Poly(H(2)/t,t).primitive()[1]
a=s.symbols('a')
k0=(a+2112*t**5/A)/12
jx=-4/(A*a);xi2=20*t-2-2/jx
F,G=norm2(s.Integer(2),k0,jx,xi2,a,None)
p0,p1=ppr(F,[t,a]),ppr(G,[t,a])
P2=Poly(s.resultant(p0.as_expr(),p1.as_expr(),a),t)
assert q2.degree()==4 and P2.degree()==45 and q2.gcd(P2).degree()==0
print('true harmonic cubic with r=2: exact quartic/resultant gcd constant')


from flint import fmpz_mpoly_ctx, fmpz_poly
from hashlib import sha256
CC=fmpz_mpoly_ctx.get(('r','t'),'lex');r,t=CC.gens()
D5=lambda x:132*x**5-330*x**4+300*x**3-120*x*x+20*x-1
A=D5(2*t);B=D5(t);Ct=4752*t**5-5280*t**4+1800*t**3-240*t**2+1
Phi=r*r*(2-r)
H=2+(3-40*t)*r-2*Ct*r*r-528*t**5*r**3
q=H-528*t**5*Phi
P=2*r*(r-2)
Xi=(40*t-3)*r*(r-2)-2*(r-2)-2*q
Gm=4*q-8*Xi+3*P
C=112*Xi**2-90*Xi*P+18*P**2+18*P*q-44*Xi*q
L=15*P-36*Xi+12*q
F=P*((16*B-11*A)*Phi+4*H)-Gm*(P*(1-r)+r*Xi)
G=P*L*(4*H-3*A*Phi-Gm)-Gm*r*C
factor1=F.factor()[1];factor2=G.factor()[1]
def tores(q):
 tr=q.to_dict();assert all(i==0 for i,j in tr)
 d=max((j for i,j in tr),default=-1)
 return fmpz_poly([tr.get((0,j),0)for j in range(d+1)])

F0=[f for f,m in factor1 if tuple(f.degrees())==(2,9)][0]
G0=[g for g,m in factor2 if tuple(g.degrees())==(5,15)][0]
R0=tores(F0.resultant(G0,'r'))
FF=[h for h,m in R0.factor()[1] if h.degree()==23][0]
Q4=[h for h,m in R0.factor()[1] if h.degree()==4][0]
from flint import fmpz_mod_poly_ctx
from sympy import primerange
def ev(p,t0,O):
 C=fmpz_mod_poly_ctx(p)
 a=[0]*(O.degrees()[0]+1)
 for (i,j),c in O.to_dict().items():a[i]+=int(c)*pow(t0,j,p)
 return C(a)
def q5(a,b):return (a-2*b)

from flint import fq_default_ctx, fq_default_poly_ctx
def check(p,tv,rv):
 F=fq_default_ctx(p,1,var='u'); Z=fq_default_poly_ctx(F); X=Z.gen()
 t,r=F(tv),F(rv)
 A,B=D5(2*t),D5(t)
 HH=lambda x:2+(3-40*t)*x-2*(4752*t**5-5280*t**4+1800*t**3-240*t**2+1)*x*x-528*t**5*x**3
 ff=X*X*(2-X)
 kap=HH(r)/(3*A*r*r*(2-r))
 rho=(16*B-5*A)/(3*A);aa=-2112*t**5/A+12*kap
 j=-8/(A*r*aa);e=j*(20*t-F(3)/2-1/r);gam=20-8*e+3*j
 Q=X*X-e*X+j;Q2=Q(2);U=7*e-3*j-16
 if Q2==0 or U==0 or Q.gcd(Q.derivative()).degree()!=0:return 'old harmonic guard'
 d=-3*(X-rho)+12*kap*(X-1)
 J=aa*(X-r)
 PP=-4*D5(t*X)/(3*A);m=F(1)/3+(A+4*B)*(X-2)/(3*A)+kap*(X-1)*(X-2)
 N,rr=divmod(12*PP+X**3*(3*X**2-15*X+20),X-2);assert rr==0 and N-ff*d==(X-1)*Q*J
 T0=4*X*d-gam*(X-1)*J
 if T0.degree()!=2:return 'true late leader degeneracy'
 T0=T0.monic()
 pi=T0[0];xi=(e-2)/j
 assert T0[1]==-(2+xi*pi)
 if pi==0 or gam==0 or any(T0(k)==0 for k in (1,2)) or T0.gcd(Q).degree()!=0:return 'late repeat'
 CH=1-3*j/(2*pi);zt=gam/4
 den=2*zt-2*CH/3-3*e+3*j/2+F(14)/3
 if den==0:return 'calibration'
 lp=Q2/den;l0=CH*lp
 if lp==F(2)/5:return 'origin donor rank'
 MP=F(4)/5*(X-1)-lp*(X-2)
 M0=(4*zt/5-l0)*(X-2)+(gam+2-e)/5
 LL=M0-CH*MP
 qq,r0=divmod((3*X-7)*Q2+Q,X-2);assert r0==0
 kv=(14-3*X**2-3*X)/12+(X-1)*qq/(3*Q2)
 br=4*lp*X**2*d/Q2-(2*X*(X-2)+12*lp*kv)*J
 LB,r0=divmod(br,T0);assert r0==0
 E=4*lp*X**2/Q2+J*MP
 B10=3*j*E+pi*LL*LB
 DG=3*j*T0+pi*d*LL
 CP=2*X*(X-2)+12*lp*kv+d*MP
 Vg=ff*DG+pi*LL*(X-1)*Q*J
 Vp=ff*CP+(X-1)*Q*E
 old=(X-1)*Q*T0
 if old.gcd(DG).gcd(CP).degree()!=0:return 'old rank'
 R=ff+2*X*(X-1)*(X-2-U)/U
 q=6*Q2*X/U
 V=ff+4*X*Q/gam
 # Check actual head recovery on both late roots, including any finite pole.
 assert (d*V-N)%T0==0
 assert (V*V-V*R-q*(PP-m*V))%T0==0
 tests=[]
 for h,v in [(DG,Vg),(CP,Vp)]:
  sq=v*v-v*h*R-q*h*(PP*h-m*v)
  b0,rm=divmod(sq,old);assert rm==0
  tests.append(b0)
 lead=B10.degree()==2 or any(v.degree()==5 for v in tests)
 g=B10.gcd(tests[0]).gcd(tests[1])
 return (B10.degree(),lead,g.degree(),str(B10.monic()) if B10.degree()>=0 else '',str(g), str(Q),str(T0))


assert [tuple(f.degrees())for f,m in factor1 if f==F0]==[(2,9)] and tuple(G0.degrees())==(5,15)
def lft(P):
 return CC.from_dict({(0,j):int(P[j])for j in range(P.degree()+1)})
_,fr=divmod(F,t*r**3*F0);_,gr=divmod(G,r**2*G0)
assert fr.is_zero() and gr.is_zero()
assert R0.degree()==50
assert sorted((g.degree(),m)for g,m in R0.factor()[1])==[(1,3),(4,6),(23,1)]
assert Q4==fmpz_poly([1,-24,180,-528,528])
def c_in(a,i,f):
 d={j:int(c)for (l,j),c in a.to_dict().items()if l==i}
 return fmpz_poly([d.get(j,0)for j in range(max(d,default=-1)+1)])%f
b0,b1,b2=[c_in(F0,i,Q4)for i in range(3)]
assert b2!=0 and b2.degree()==3 and b0==4*b2 and b1==-4*b2
print('finite r other than 2: exact degree-50 projection; quartic component forces (r-2)^2 with nonzero coefficient')
p,tt,rv=31,9,25
ct=fmpz_mod_poly_ctx(p);fp=ct(FF.coeffs())
assert fp.degree()==23 and fp(tt)==0 and fp.derivative()(tt)!=0
f0,g0=ev(p,tt,F0),ev(p,tt,G0)
assert f0.degree()==2 and f0.gcd(g0)==ct.gen()-rv
assert check(p,tt,rv)==(2,True,0,'x^2 + 23*x + 16','1','x^2 + 2*x + 20','x^2 + 26*x + 16')
print('degree 23 at (31,9): r=25, late quadratic x²+26x+16, true tenth x²+23x+16 fails both squares jointly')


from flint import nmod_poly
from itertools import combinations
D5=lambda x:132*x**5-330*x**4+300*x**3-120*x*x+20*x-1

p,t=17,1
Fv=nmod_poly([1,0,-240,1800,-4620,3960],p)
assert Fv.degree()==5 and Fv(t)==0 and Fv.derivative()(t)!=0
A=D5(2*t)%p; B=D5(t)%p
assert A!=0 and A==2*B%p
x=nmod_poly([0,1],p);f=x*x*(2-x)
H=2+(3-40*t)*x-2*(4752*t**5-5280*t**4+1800*t**3-240*t*t+1)*x**2-528*t**5*x**3-3*A*pow(4,-1,p)*f
assert H.degree()==3 and sorted((int(x),m)for x,m in H.roots())==[(4,1),(6,1),(14,1)]
for S,L in combinations([4,6,14],2):
 xi=(S+L-2)*pow(S*L,-1,p)%p
 assert [(y,z)for y,z in combinations([1,4,6,14],2)if (y+z-2-xi*y*z)%p==0]==[(S,L)]
 assert (20-8*(S+L)+3*S*L)%p!=0
print('D identically zero: degree-five scale (17,1) leaves only the old harmonic pair, where unequal gamma contradicts both secants')
print('active genuine cubic X-divisible: distinct sixth/seventh force a common eighth/ninth clock')
