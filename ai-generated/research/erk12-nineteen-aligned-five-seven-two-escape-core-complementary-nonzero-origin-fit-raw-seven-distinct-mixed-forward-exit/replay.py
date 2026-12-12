#!/usr/bin/env python3
# Exact real ERK12 radial marker, raw seven and distinct mixed 8/9.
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
aa=(a-3)*(a-4)*b*b+(a*a+4*a-20)*b - 8*(a*a-3*a+1)
vd=(a-2)**2
vn=b*(a-b)*(3*a*b-8*a-8*b+20)
qn=-4*vd*(b-1)*(b-2)
hn=2*b*aa-2*(vn-vd*f(b)+2*vd*b*(b-1))
en=2*aa+(hn-qn)/2
ld=vn*(b-1)*(b-2)
ln=vd*(D(t*b)+k*b**3*T(b)/12)-vn*(L(b)+k*(14-3*b*b-3*b)/12)
A0=ld*(j0*aa*aa-j2*hn*aa-j3*en*hn)-ln*hn*(en-2*aa)
A1=ld*(j1*aa*aa+j2*en*aa+j3*(en*en-hn*aa))-ln*(2*en*aa-en*en+hn*aa)
B=dv(D(t*a)-D2*a**3*T(a)/16,a-2)

A=[]
for g0,den in ((A0,b*(b-1)*(b-2)),(A1,(b-1)*(b-2))):
 v=dv(g0,den)
 old=v.compose(t,a,a,x)
 assert old%B==0
 A.append(dv(v-old,b-a))
assert [v.degrees() for v in A]==[(5,10,5,0),(5,12,6,0)]
P=dv(A[0].resultant(A[1],'b'),a*a*(a-2)**14)
Y=B.resultant(P,'a')
F0=dv(dv(Y,Y.gcd(Y.derivative('t'))),t)
assert Y.degrees()==(518,0,0,0) and F0.degrees()==(209,0,0,0)
parts=F0.factor()[1]
assert all(m==1 for _,m in parts)
assert sorted(f.degrees()[0]for f,_ in parts)==[4,4,5,5,10,14,15,38,55,59]
print('Distinct mixed pair: exact virtual b=a removal, scale projection degree 518, guarded squarefree degree 209.',flush=True)

def evala(f,v):return f.compose(t,C.constant(v),b,x)
def evalb(f,v):return f.compose(t,a,C.constant(v),x)
oldb=[evalb(s,1) for u in A for s in (u,u.derivative('b'))]
# Clearing a degree-two polynomial for the two virtual clean labels.
product=(8*x-20)/3
rem=[[one,o],[o,one]]
for i in range(2,5):
 z0=rem[-1]
 rem.append([-product*z0[1],z0[0]+x*z0[1]])
Lclean=[sum((cf(B,1,i)*r[j]for i,r in enumerate(rem)),o)for j in (0,1)]
Nclean=Lclean[0].resultant(Lclean[1],'x')
Pguard=A[0].resultant(aa,'b')
Ng=B.resultant(Pguard,'a')

from flint import fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
from itertools import combinations
prime=1609
assert all(prime%d!=0 for d in range(2,41))
Up=fmpz_mod_poly_ctx(prime)
def mr(v):return int(v.numerator)*pow(int(v.denominator),-1,prime)%prime
def uv(q):
 d=q.to_dict()
 return Up([mr(d.get((i,0,0,0),fmpq(0))) for i in range(q.degrees()[0]+1)])
tmod=uv(F0)
assert tmod.degree()==209 and tmod.gcd(tmod.derivative()).degree()==0 and tmod(0)!=0

Qraw=aa*b*b-en*b+hn
Vraw=A[0].resultant(Qraw,'b')
Vprojection=B.resultant(Vraw,'a')
counts={}; unit_tests=[]; harmonic_tests=[]
for factor,_ in parts:
 deg=factor.degrees()[0]
 if deg==4:lab='old2' if evala(B,2)%factor==0 else 'a4'
 elif deg==5:lab='drop' if cf(B,1,4)%factor==0 else 'a3'
 else:lab=deg
 if lab in ('old2','a3','a4'):
  old={'old2':2,'a3':3,'a4':4}[lab]
  assert evala(B,old)%factor==0 and evala(P,old)%factor==0
  if lab!='old2':
   assert [evala(v,old).degrees()[2] for v in A]==[4,5]
 if lab=='drop':
  assert cf(B,1,4)%factor==0
  assert all(cf(P,1,j)%factor==0 for j in range(70,75))
 if lab==10:
  assert all(B.resultant(w,'a')%factor==0 for w in oldb)
 if lab==14:
  assert Nclean%factor==0
 if lab in (15,55):
  assert Ng%factor==0

 if lab==38:
  assert Vprojection%factor==0

 fp=uv(factor)
 assert fp.degree()==deg
 for fi,m in fp.factor()[1]:
  assert m==1
  if lab==14:
   F=fq_default_ctx(prime,2*fi.degree(),var='s')
   Z=fq_default_poly_ctx(F)
   ts0=Z([F(int(v)) for v in fi.coeffs()]).roots()
   assert len(ts0)==fi.degree() and all(m==1 for _,m in ts0)
   ts=ts0[0][0]
  else:
   F=fq_default_ctx(modulus=fi,var='s',check_modulus=False)
   Z=fq_default_poly_ctx(F);ts=F.gen()
  z=Z.gen()
  assert ts!=0 and Z([F(int(v))for v in fi.coeffs()])(ts)==0
  tp=[ts**i for i in range(70)]
  def at(poly,axis,a0=None,b0=None):
   arr=[F(0)for _ in range(poly.degrees()[axis]+1)]
   ap=None if a0 is None else [a0**i for i in range(poly.degrees()[1]+1)]
   bp=None if b0 is None else [b0**i for i in range(poly.degrees()[2]+1)]
   for k,v in poly.to_dict().items():
    arr[k[axis]]+=F(mr(v))*tp[k[0]]*(F(1)if ap is None else ap[k[1]])*(F(1)if bp is None else bp[k[2]])
   return Z(arr)
  ba,pa=at(B,1),at(P,1)
  ga=ba.gcd(pa)
  counts[lab]=counts.get(lab,0)+fi.degree()

  if lab=='drop':
   assert ba.degree()==3 and pa.degree()==69 and ga.degree()==0
   continue
  assert ba.degree()==4
  if lab==14:
   c0,c1=[at(w,3)for w in Lclean]
   assert c0.degree()==3 and c1.degree()==3
   gc=c0.gcd(c1)
   assert gc.degree()==1
   ss=-gc[0]/gc[1]
   quad=z*z-ss*z+(8*ss-20)/3
   assert ga.monic()==quad
   rr=quad.roots()
   assert len(rr)==2 and all(m==1 for _,m in rr)
   for i,(a0,_) in enumerate(rr):
    b0=rr[1-i][0]
    assert a0 not in (0,1,2) and b0 not in (0,1,2)
    ab0,ab1=[at(w,2,a0)for w in A]
    assert ab0.degree()==5 and ab1.degree()==6 and ab0.gcd(ab1).monic()==z-b0
   continue

  assert ga.degree()==1
  a0=-ga[0]/ga[1]
  if lab in ('old2','a3','a4'):
   assert a0==old
   if lab!='old2':
    b0,b1=[at(w,2,a0)for w in A]
    assert b0.degree()==4 and b1.degree()==5 and b0.gcd(b1).degree()==0
   continue

  assert a0 not in (0,1,2)
  if lab==10:
   assert ba.derivative()(a0)!=0
   assert all(ba.gcd(at(w,1)).monic()==ga.monic()for w in oldb)
   b0,b1=[at(w,2,a0)for w in A]
   assert b0.degree()==5 and b1.degree()==6 and b0.gcd(b1).monic()==(z-1)**2
   continue

  if lab in(15,55):
   assert ba.derivative()(a0)!=0 and ba.gcd(at(Pguard,1)).monic()==ga.monic()
  b01,b11=[at(w,2,a0)for w in A]
  gb=b01.gcd(b11)
  assert b01.degree()==5 and b11.degree()==6 and gb.degree()==1
  b0=-gb[0]/gb[1]
  if lab in(15,55):
   assert b01.derivative()(b0)!=0 and b01.gcd(at(aa,2,a0)).monic()==gb.monic()
   continue

  assert lab in(38,59) and b0 not in (0,1,2,a0)
  def sc(w):
   direct=sum((F(mr(v))*ts**kt*a0**ka*b0**kb for (kt,ka,kb,kx),v in w.to_dict().items()if kx==0),F(0))
   horner=at(w,2,a0)(b0)
   outer=at(w,3,a0,b0)
   assert w.degrees()[3]==0 and outer==Z(direct) and horner==direct
   return direct
  qd,hh,ee,q2=map(sc,(aa,hn,en,qn))
  assert qd!=0 and q2!=0
  if lab==38:
   qbx=at(Qraw,2,a0)
   assert qbx.degree()==Qraw.degrees()[2]==4 and qbx(b0)==0
   assert ba.derivative()(a0)!=0 and ba.gcd(at(Vraw,1)).monic()==ga.monic()
   assert b01.derivative()(b0)!=0 and b01.gcd(qbx).monic()==gb.monic()
   harmonic_tests.append(fi.degree())
   continue

  # The ordinary scale roots are reconstructed above without any late pair.
  vn0,vd0,ln0,ld0=map(sc,(vn,vd,ln,ld))
  Tb=3*a0*a0-15*a0+20
  assert vd0!=0 and ld0!=0 and Tb!=0
  ev0=ee/qd;hv=hh/qd;q20=q2/qd
  qr=z*z-ev0*z+hv
  Hpoly=(z-1)*qr
  assert qr(b0)!=0
  assert Hpoly.gcd(Hpoly.derivative()).degree()==0 and Hpoly.gcd(z*(z-2)).degree()==0
  kell=(-3*Z([F(w) for w in [-1,20,-120,300,-330,132]])(2*ts)/4)
  DDz=Z([F(w)for w in[-1,20,-120,300,-330,132]])
  q=lambda n,m:F(n)/m
  hm=z*z*(2-z);wh=z*z*(z-1)*(3*z-7)/3
  vv=hm-4*(z-1)*qr/q20
  Mmark=DDz(ts)*(2-z)-DDz(2*ts)*(z-1)/4+(ln0/ld0)*(z-1)*(z-2)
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
   P0=P_+(-C2/4-P_(2))*Hpoly/q20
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
  Vb=vv(b0);Wa=W0(a0,F(0));Wb=W0(b0,Vb)
  assert Vb==vn0/vd0 and Vb!=0
  assert DDz(ts*a0)==kell*Wa and DDz(ts*b0)==Mmark(b0)*Vb+kell*Wb
  Ec=[]
  for y,v,w in ((a0,F(0),Wa),(b0,Vb,Wb)):
   du=(y-1)*v-dot(olddriver,B0(y,v))[0]
   ff=[y**5,y*y*v,w]
   Ec.append([ff[j]-dot(SS[j],B0(y,v))-Ql[j]*du for j in range(3)]+[Z(kell*du)])
  for raw in (False,True):
   vr=vv if raw else Z(0)
   Wrx=W0(z,vr)
   Bc=[dot(SS[j],g0(z,vr))-scr(j,z)-vr*Qp[j]-Wrx*Ql[j]for j in range(3)]
   Bc.append(vr*Mmark+kell*Wrx-DDz(ts*z))
   cut=(z-1)*(z-2)*qr*(z-b0) if raw else (z-2)*(z-a0)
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
   assert [ff1.degree()for ff1 in gg]==([2,1,1,1] if raw else [5,4,4,4])

   assert hh1.degree()==0
   unit_tests.append((fi.degree(),raw))

assert counts=={'old2':4,'a4':4,'a3':5,'drop':5,10:10,14:14,15:15,55:55,38:38,59:59}
assert sorted(harmonic_tests)==[1,2,9,13,13]
assert sum(d for d,raw in unit_tests if raw)==sum(d for d,raw in unit_tests if not raw)==59
print('Exact degree-38 raw harmonic collision, both simple unique lifts at 38 residue scale slots.',flush=True)
print('All 59 other scales fail both true tenth row statuses (raw degrees (2,1,1,1), clean (5,4,4,4)); every donor/marker and scalar-substitution guard checked.',flush=True)
