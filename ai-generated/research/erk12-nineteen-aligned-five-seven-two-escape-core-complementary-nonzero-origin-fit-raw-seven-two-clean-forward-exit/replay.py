#!/usr/bin/env python3
# Real ERK12 radial marker, raw seven and two clean eighth/ninth rows.
# Characteristic-zero identities used before the finite scale check.
import sympy as sp
x0,a0,b0,e0,h0,s0,p0,z0,jj0,jj1,jj2,jj3=sp.symbols('x a b e h s p z j0 j1 j2 j3')
f0=x0*x0*(2-x0);q0=x0*x0-e0*x0+h0
T0=lambda x:3*x*x-15*x+20
g0=[x0*x0/2,x0**3/3,x0**4/4,0,x0**5/5]
W00=-x0**3*T0(x0)/12
paid=x0*(x0-1)*(x0-2)*q0
def fit0(F,gam):
 r=sp.Poly(sp.rem(F-gam*f0,paid,x0),x0);c=5*r.nth(4)/4
 u=sp.Poly(r.as_expr()-(x0-2)*c*f0/5,x0)
 return [u.nth(1),u.nth(2),u.nth(3),gam-c/5,c]
Fs=[x0**5,x0*x0*f0,x0*x0*(x0-1)*(3*x0-7)/3]
gammas=[0,4,-sp.Rational(1,3)]
pure=[x0**6/6,0,0];fixed=[-1,3,0]
slopes=[sp.cancel((sum(w*g for w,g in zip(fit0(F,gam),g0))-r-F0*W00)/((x0-2)*W00))
        for F,gam,r,F0 in zip(Fs,gammas,pure,fixed)]
assert sp.cancel(slopes[0]-(x0-2)*(-3*e0*x0+3*h0+2*x0*x0+2*x0)/(x0*T0(x0)))==0
assert sp.cancel(slopes[0]+slopes[1]-2*(x0-2)**2/T0(x0))==0
assert sp.expand(2*(a0-2)**2*T0(b0)-2*(b0-2)**2*T0(a0)
                 +2*(a0-b0)*(3*a0*b0-8*a0-8*b0+20))==0
dif=sp.factor((slopes[0].subs(x0,a0)-slopes[0].subs(x0,b0)).subs(b0,(8*a0-20)/(3*a0-8)))
lin=4*a0*(2*a0-5)*(e0-2)-(3*a0*a0-6*a0-4)*h0
fac=3*(a0-2)*(3*a0-10)/(8*a0*(2*a0-5)*T0(a0))
assert sp.cancel(dif-fac*lin)==0
assert sp.cancel((3*a0*a0-6*a0-4)/(4*a0*(2*a0-5))
                 -((a0+b0-2)/(a0*b0)).subs(b0,(8*a0-20)/(3*a0-8)))==0
F0,F1=h0*(e0-2),2*e0-e0*e0+h0
J0=jj0-jj2*h0-jj3*e0*h0;J1=jj1+jj2*e0+jj3*(e0*e0-h0)
assert sp.expand((J0*F1-J1*F0).subs(e0,2+z0*h0)
                 -h0*(jj0*(1-2*z0)-h0*(jj0*z0*z0+jj1*z0+jj2+2*jj3)))==0

from flint import fmpq_mpoly_ctx,fmpq
C=fmpq_mpoly_ctx.get(('t','a','b','x'));t,a,b,x=C.gens();o=C.constant(0);one=C.constant(1)
def D(y):return sum((z*y**i for i,z in enumerate([-1,20,-120,300,-330,132])),o)
def dv(f,g):
 q,r=divmod(f,g);assert r==0;return q
def cf(f,j,i):
 return C.from_dict({tuple(0 if k==j else n for k,n in enumerate(a)):c for a,c in f.to_dict().items()if a[j]==i})
f=lambda y:y*y*(2-y)
T=lambda y:3*y*y-15*y+20
WH=lambda y:y*y*(y-1)*(3*y-7)/3
D2=D(2*t);k=-3*D2/4
L=lambda x:D(t)*(2-x)-D2*(x-1)/4
J=dv(D(t*x)-k*WH(x)-f(x)*L(x),(x-1)*(x-2))
j0,j1,j2,j3=[cf(J,3,i)for i in range(4)]
B=dv(D(t*a)-D2*a**3*T(a)/16,a-2)

product=(8*x-20)/3
rem=[[one,o],[o,one]]
for i in range(2,5):
 z0=rem[-1]
 rem.append([-product*z0[1],z0[0]+x*z0[1]])
Lclean=[sum((cf(B,1,i)*r[j]for i,r in enumerate(rem)),o)for j in (0,1)]
Nclean=Lclean[0].resultant(Lclean[1],'x')

from flint import fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
prime=1609
U=fmpz_mod_poly_ctx(prime)
def mr(v):return int(v.numerator)*pow(int(v.denominator),-1,prime)%prime
def uv(f):return U([mr(f.to_dict().get((i,0,0,0),fmpq(0)))for i in range(f.degrees()[0]+1)])
counts={}

from itertools import combinations
for u,m in Nclean.factor()[1]:
 d=u.degrees()[0]
 if d==1:
  assert u==t and m==1
  continue
 assert d in (5,14)
 can=uv(u)
 assert can.degree()==d and can.gcd(can.derivative()).degree()==0 and can(0)!=0
 for fi,m0 in can.factor()[1]:
  F=fq_default_ctx(prime,2*fi.degree(),var='s')
  Z=fq_default_poly_ctx(F);z=Z.gen()
  roots=Z([F(int(v))for v in fi.coeffs()]).roots()
  assert len(roots)==fi.degree() and all(m==1 for _,m in roots)
  ts=roots[0][0]
  def at(poly,j):
   bb=[F(0)for _ in range(poly.degrees()[j]+1)]
   for v,w in poly.to_dict().items():bb[v[j]]+=F(mr(w))*ts**v[0]
   return Z(bb)
  l0,l1=[at(y,3)for y in Lclean]
  gg=l0.gcd(l1)
  if d==5:
   assert all(cf(v,3,3)%u==0 for v in Lclean)
   assert [l0.degree(),l1.degree()]==[2,2] and gg.degree()==0
   counts.setdefault(d,[]).append(fi.degree())
   continue
  assert [l0.degree(),l1.degree()]==[3,3] and gg.degree()==1
  ss=-gg[0]/gg[1];p0=(8*ss-20)/3
  assert p0!=0
  zeta=(ss-2)/p0
  js=[at(cf(J,3,i),3)[0]for i in range(4)]
  hhLead=js[0]*zeta*zeta+js[1]*zeta+js[2]+2*js[3]
  assert p0!=0 and hhLead!=0
  hh=js[0]*(1-2*zeta)/hhLead;ee=2+zeta*hh;qr=z*z-ee*z+hh
  clean=z*z-ss*z+p0
  assert hh!=0 and qr(1)!=0 and qr(2)!=0 and qr.gcd(qr.derivative()).degree()==0
  assert clean.gcd(clean.derivative()).degree()==0 and clean.gcd(z*(z-2)).degree()==0
  cc=clean.roots()
  assert len(cc)==2 and all(m==1 for _,m in cc)
  Rf=(2*z*z-z**3)%qr;RJ=Z(js)%qr
  fi0=0 if Rf[0]!=0 else 1
  assert Rf[fi0]!=0
  ell=RJ[fi0]/Rf[fi0]
  assert RJ==ell*Rf
  counts.setdefault(d,[]).append(fi.degree())
  for a0,b0 in [(cc[0][0],cc[1][0]),(cc[1][0],cc[0][0])]:
   Hpoly=(z-1)*qr
   assert Hpoly.gcd(Hpoly.derivative()).degree()==0 and Hpoly.gcd(z*(z-2)).degree()==0
   kell=(-3*Z([F(w) for w in [-1,20,-120,300,-330,132]])(2*ts)/4)
   DDz=Z([F(w)for w in[-1,20,-120,300,-330,132]])
   q=lambda n,m:F(n)/m
   hm=z*z*(2-z);wh=z*z*(z-1)*(3*z-7)/3
   vv=hm-4*(z-1)*qr/qr(2)
   Mmark=DDz(ts)*(2-z)-DDz(2*ts)*(z-1)/4+ell*(z-1)*(z-2)
   W0=lambda x,v:(-x**3*(3*x*x-15*x+20)+(14-3*x*x-3*x)*v)/12
   B0=lambda x,v:[x,x*x,x**3,v,x**4+q(1,5)*(x-1)*v]
   g0=lambda x,v:[(x*x-v)/2,(x**3-v)/3,(x**4+(x-2)*v)/4,
                  (1-x)*v,(x**5+v*(x*x+x-3))/5]
   dot=lambda a,b:sum((u*v for u,v in zip(a,b)),Z(0))
   fp=z*Hpoly*(z-2)
   def fit(ff,gamma):
    p=(ff-gamma*hm)%fp
    c=q(5,4)*p[4]
    v=p-(z-2)*c*hm/5
    return [v[1],v[2],v[3],gamma-c/5,c]
   olddriver=fit((z-1)*hm,F(1))
   assert dot(olddriver,g0(z,Z(0)))==W0(z,Z(0))
   assert dot(olddriver,g0(z,vv))==W0(z,vv)
   SS=[fit(z**5,F(0)),fit(z*z*hm,F(4)),fit(wh,q(-1,3))]
   assert kell!=0
   checktargets=[lambda x,v:(x-1)*v,lambda x,v:x**5,lambda x,v:x*x*v,W0]
   for co,goal in zip([olddriver]+SS,checktargets):
    assert (dot(co,B0(z,hm))-goal(z,hm))%Hpoly==0
    for u,v in ((F(0),F(0)),(F(2),F(-4)),(F(2),F(0))):
     assert dot(co,B0(u,v))==Z(goal(u,v))
   assert vv(2)==-4
   scr=lambda j,x:x**6/6 if j==0 else x*0
   hp=-(z-1)*(3*z-7)/3+(vv-hm)/12
   Ql=[];Qp=[]
   for j,c in enumerate(SS):
    Vc=(-1,3,0)[j]
    Ch=dot(c,g0(z,hm))-scr(j,z)-Vc*wh
    Ph= (Ch // (z*z))
    assert Ch% (z*z)==0
    P_=(Ph*(2-z).inverse_mod(Hpoly))%Hpoly
    C2=(dot(c,g0(F(2),F(-4)))-scr(j,F(2))-Vc*W0(F(2),F(-4)))[0]
    P0=P_+(-C2/4-P_(2))*Hpoly/qr(2)
    slope_den=(a0-2)*W0(a0,F(0))
    assert slope_den!=0
    phase=(dot(c,g0(a0,F(0)))[0]-scr(j,a0)-Vc*W0(a0,F(0)))/slope_den
    L1=Vc+phase*(z-2)
    P1=P0-phase*hp
    assert (dot(c,B0(z,hm))-(z**5,z*z*hm,wh)[j])%Hpoly==0
    assert (dot(c,g0(z,hm))-scr(j,z)-hm*P1-wh*L1)%Hpoly==0
    assert (dot(c,g0(z,Z(0)))-scr(j,z)-W0(z,Z(0))*L1)(a0)==0
    assert (dot(c,g0(z,Z(0)))-scr(j,z)-W0(z,Z(0))*L1)(2)==0
    assert dot(c,g0(F(2),F(-4)))==Z(scr(j,F(2)))+F(-4)*P1(2)+W0(F(2),F(-4))*L1(2)
    assert dot(c,g0(F(0),F(0)))==0
    Ql.append(L1);Qp.append(P1)
   assert a0 not in (0,2) and b0 not in (0,2,a0)
   assert W0(a0,F(0))!=0 and W0(b0,F(0))!=0
   assert DDz(ts*a0)==kell*W0(a0,F(0)) and DDz(ts*b0)==kell*W0(b0,F(0))
   Ec=[]
   for y,v,w in ((a0,F(0),W0(a0,F(0))),(b0,F(0),W0(b0,F(0)))):
    du=(y-1)*v-dot(olddriver,B0(y,v))[0]
    ff=[y**5,y*y*v,w]
    Ec.append([ff[j]-dot(SS[j],B0(y,v))-Ql[j]*du for j in range(3)]+[Z(kell*du)])
   for raw in (False,True):
    vr=vv if raw else Z(0)
    Wrx=W0(z,vr)
    Bc=[dot(SS[j],g0(z,vr))-scr(j,z)-vr*Qp[j]-Wrx*Ql[j]for j in range(3)]
    Bc.append(vr*Mmark+kell*Wrx-DDz(ts*z))
    cut=(z-1)*(z-2)*qr if raw else (z-2)*(z-a0)*(z-b0)
    assert all(poly%cut==0 for poly in Bc)
    aa1,bb1=Ec
    assert all((aa1[i]*bb1[j]-aa1[j]*bb1[i]).degree()<=1 for i,j in combinations(range(4),2))
    gg=[]
    for i,j,k0 in combinations(range(4),3):
     poly=Bc[i]*(aa1[j]*bb1[k0]-aa1[k0]*bb1[j])-Bc[j]*(aa1[i]*bb1[k0]-aa1[k0]*bb1[i])+Bc[k0]*(aa1[i]*bb1[j]-aa1[j]*bb1[i])
     qq,rem=divmod(poly,cut)
     assert rem==0
     gg.append(qq)
    hh1=gg[0]
    for ff1 in gg[1:]:hh1=hh1.gcd(ff1)


    assert [gg0.degree()for gg0 in gg]==([3,2,2,2]if raw else [4,3,3,3])
    assert hh1.degree()==0
assert {d:sorted(v)for d,v in counts.items()}=={5:[5],14:[1,2,11]}
print('Both clean rows: exact degree-30 scale projection, degree-5 true drops excluded, 14 regular scale slots.',flush=True)
print('Linear harmonic recovery and affine/raw anchor guards: all 14 scale slots and both clean orientations.',flush=True)
print('Actual tenth minors: both statuses excluded (raw 3,2,2,2; clean 4,3,3,3).',flush=True)
