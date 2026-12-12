#!/usr/bin/env python3
# Actual ERK12 forward tenth for the two same-clock mixed orientations.
from itertools import combinations

def tenth(F,Z0,z,ts,aa,qr,ell,raw_first,expected_raw=None):
  q20=qr(2)
  assert q20!=0
  Hpoly=(z-1)*qr
  assert Hpoly.gcd(Hpoly.derivative()).degree()==0 and Hpoly.gcd(z*(z-2)).degree()==0
  kell=(-3*Z0([F(w) for w in [-1,20,-120,300,-330,132]])(2*ts)/4)
  DDz=Z0([F(w)for w in[-1,20,-120,300,-330,132]])
  q=lambda n,m:F(n)/m
  hm=z*z*(2-z);wh=z*z*(z-1)*(3*z-7)/3
  vv=hm-4*(z-1)*qr/q20
  Mmark=DDz(ts)*(2-z)-DDz(2*ts)*(z-1)/4+ell*(z-1)*(z-2)
  W0=lambda x,v:(-x**3*(3*x*x-15*x+20)+(14-3*x*x-3*x)*v)/12
  B0=lambda x,v:[x,x*x,x**3,v,x**4+q(1,5)*(x-1)*v]
  g0=lambda x,v:[(x*x-v)/2,(x**3-v)/3,(x**4+(x-2)*v)/4,
                 (1-x)*v,(x**5+v*(x*x+x-3))/5]
  dot=lambda a,b:sum((u*v for u,v in zip(a,b)),Z0(0))
  fp=z*Hpoly*(z-2)
  def fit(ff,gamma):
   p=(ff-gamma*hm)%fp
   c=q(5,4)*p[4]
   v=p-(z-2)*c*hm/5
   return [v[1],v[2],v[3],gamma-c/5,c]
  olddriver=fit((z-1)*hm,F(1))
  assert dot(olddriver,g0(z,Z0(0)))==W0(z,Z0(0))
  assert dot(olddriver,g0(z,vv))==W0(z,vv)
  SS=[fit(z**5,F(0)),fit(z*z*hm,F(4)),fit(wh,q(-1,3))]
  assert kell!=0
  checktargets=[lambda x,v:(x-1)*v,lambda x,v:x**5,lambda x,v:x*x*v,W0]
  for co,goal in zip([olddriver]+SS,checktargets):
   assert (dot(co,B0(z,hm))-goal(z,hm))%Hpoly==0
   for u,v in ((F(0),F(0)),(F(2),F(-4)),(F(2),F(0))):
    assert dot(co,B0(u,v))==Z0(goal(u,v))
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
   vc=vv(aa) if raw_first else F(0)
   wc=W0(aa,vc)
   slope_den=(aa-2)*wc-vc*hp(aa)
   assert slope_den!=0
   phase=(dot(c,g0(aa,vc))[0]-scr(j,aa)-Vc*wc-vc*P0(aa))/slope_den
   L1=Vc+phase*(z-2)
   P1=P0-phase*hp
   assert (dot(c,B0(z,hm))-(z**5,z*z*hm,wh)[j])%Hpoly==0
   assert (dot(c,g0(z,hm))-scr(j,z)-hm*P1-wh*L1)%Hpoly==0
   assert dot(c,g0(aa,vc))==Z0(scr(j,aa)+vc*P1(aa)+wc*L1(aa))
   assert (dot(c,g0(z,Z0(0)))-scr(j,z)-W0(z,Z0(0))*L1)(2)==0
   assert dot(c,g0(F(2),F(-4)))==Z0(scr(j,F(2)))+F(-4)*P1(2)+W0(F(2),F(-4))*L1(2)
   assert dot(c,g0(F(0),F(0)))==0
   Ql.append(L1);Qp.append(P1)
  va=vv(aa)
  assert aa not in (0,1,2) and va!=0 and qr(aa)!=0
  Ja=aa*aa-6*aa+10
  assert Ja!=0
  if raw_first:
   assert va==expected_raw
   wg=2*(aa-1)*va+aa*aa*Ja
   assert wg!=0
   Wraw=W0(aa,va)
   Wclean=-aa**4*Ja*(va+aa*(3*aa*aa-15*aa+20))/(12*wg)
   rebate=(aa-1)*va-dot(olddriver,B0(aa,va))[0]
   assert rebate!=0
   tap=(Wclean-W0(aa,F(0)))/rebate
   pair=((va,Wraw),(F(0),Wclean))
  else:
   Wclean=W0(aa,F(0))
   Wraw=W0(aa,va)-5*va*(aa-2)**2*(va-hm(aa))/(12*aa*Ja)
   rebate=-dot(olddriver,B0(aa,F(0)))[0]
   assert rebate!=0
   tap=-va*(va-hm(aa))/(3*aa**3*Ja)
   assert Wraw==W0(aa,va)+tap*rebate
   pair=((F(0),Wclean),(va,Wraw))
  assert Wclean!=0 and DDz(ts*aa)==kell*Wclean and DDz(ts*aa)==Mmark(aa)*va+kell*Wraw
  Ec=[]
  for v,w in pair:
   y=aa
   du=(y-1)*v-dot(olddriver,B0(y,v))[0]
   ff=[y**5,y*y*v,w]
   Ec.append([ff[j]-dot(SS[j],B0(y,v))-Ql[j]*du for j in range(3)]+[Z0(kell*du)])
  for raw in (False,True):
   vr=vv if raw else Z0(0)
   Wrx=W0(z,vr)
   Bc=[dot(SS[j],g0(z,vr))-scr(j,z)-vr*Qp[j]-Wrx*Ql[j]for j in range(3)]
   Bc.append(vr*Mmark+kell*Wrx-DDz(ts*z))
   old=(z-1)*(z-2)*qr if raw else z-2
   cut=old*(z-aa)
   paired=(not raw_first)==raw
   assert all(poly%(old if paired else cut)==0 for poly in Bc)
   if paired:
    assert all(p(aa)+tap*v(aa)==0 for p,v in zip(Bc,Ec[0]))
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
   if raw:
    assert gg[0].degree()==2 and all(v.degree()<=1 for v in gg[1:])
   else:
    assert [v.degree()for v in gg]==[5,4,4,4]
   assert hh1.degree()==0

def clean_first():
 from flint import fmpq_mpoly_ctx, fmpq
 C=fmpq_mpoly_ctx.get(('t','a','h','x'));t,a,h,x=C.gens();o=C.constant(0);one=C.constant(1)
 def dv(a,b):
  q,r=divmod(a,b);assert r==0;return q
 def cf(f,j,k):
  return C.from_dict({tuple(0 if i==j else u for i,u in enumerate(a)):b for a,b in f.to_dict().items()if a[j]==k})
 D=lambda x:sum((a*x**i for i,a in enumerate([-1,20,-120,300,-330,132])),o)
 K=-3*D(2*t)/4
 f=x*x*(2-x);WH=x*x*(x-1)*(3*x-7)/3
 L=lambda x:D(t)*(2-x)-D(2*t)*(x-1)/4
 J=dv(D(t*x)-K*WH-f*L(x),(x-1)*(x-2))
 j0,j1,j2,j3=[cf(J,3,i)for i in range(4)]
 L2=a*a-6*a+10
 M0=2*(a-1);E0=2*a*a+M0*h
 Gden=12*(a-1)*(a-2)*L2
 Gnum=-(h*(12*L(a)+K*(14-3*a*a-3*a))*L2+20*K*(a-1)*(a-2)*(a*a-h))
 A0=Gden*a*a*(j0-j2*h)-Gden*j3*E0*h-Gnum*M0*h
 A1=Gden*(a**4*j1+a*a*j2*E0+j3*(E0*E0-a**4*h))-Gnum*(a**4-E0*M0)

 A0p=dv(A0,(a-2)*(a-1))
 A1p=dv(A1,a-2)
 P=A0p.resultant(A1p,'h')
 P=dv(P,a**4*(a*a-6*a+10))
 B=dv(D(t*a)-D(2*t)*a**3*(3*a*a-15*a+20)/16,a-2)
 Z=B.resultant(P,'a')
 Q=dv(dv(Z,Z.gcd(Z.derivative('t'))),t)

 from itertools import combinations
 from flint import fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
 prime=1609
 U=fmpz_mod_poly_ctx(prime)
 def mr(a):return int(a.numerator)*pow(int(a.denominator),-1,prime)%prime
 def univ(q):
  d=q.to_dict()
  return U([mr(d.get((j,0,0,0),fmpq(0)))for j in range(q.degrees()[0]+1)])

 assert Z.degrees()==(125,0,0,0) and Q.degrees()==(76,0,0,0)
 parts=Q.factor()[1]
 assert sorted(f.degrees()[0] for f,m in parts)==[4,5,5,14,23,25]
 assert all(m==1 for _,m in parts)
 qmod=univ(Q)
 assert qmod.degree()==76 and qmod.gcd(qmod.derivative()).degree()==0
 print('Clean-first equal pair: exact scale projection degree 125, squarefree guarded degree 76.',flush=True)

 counts={}
 for g,_ in parts:
  n=g.degrees()[0]
  lab= n if n!=5 else ('drop' if cf(B,1,4)%g==0 else 'old1')
  def eval_a(X,i):
   return X.compose(t,C.constant(i),h,x)
  if lab in (4,'old1'):
   old=2 if lab==4 else 1
   assert eval_a(B,old)%g==0 and eval_a(P,old)%g==0
  if lab=='drop':
   assert cf(B,1,4)%g==0
   assert all(cf(P,1,i)%g==0 for i in (14,15))
  if lab in (14,25):
   W=([v.compose(t,a,a*a,x)for v in (A0p,A1p)] if lab==14 else [cf(v,2,2)for v in (A0p,A1p)])
   assert all(B.resultant(w,'a')%g==0 for w in W)
  fp=univ(g)
  assert fp.degree()==n
  for fi,m in fp.factor()[1]:
   assert m==1
   F=fq_default_ctx(modulus=fi,var='s',check_modulus=False)
   Z0=fq_default_poly_ctx(F)
   z,tt=Z0.gen(),F.gen()
   assert tt!=0 and Z0([F(int(b))for b in fi.coeffs()])(tt)==0
   def at(poly,axis,aa=None):
    vc=[F(0) for _ in range(poly.degrees()[axis]+1)]
    ts=[tt**i for i in range(poly.degrees()[0]+1)]
    ac=None if aa is None else [aa**i for i in range(poly.degrees()[1]+1)]
    for dd,c in poly.to_dict().items():
     vc[dd[axis]]+=F(mr(c))*ts[dd[0]]*(F(1)if ac is None else ac[dd[1]])
    return Z0(vc)
   b0,p0=at(B,1),at(P,1)
   ga=b0.gcd(p0)
   counts[lab]=counts.get(lab,0)+fi.degree()
   if lab=='drop':
    assert b0.degree()==3 and p0.degree()==13 and ga.degree()==0
    continue
   assert b0.degree()==4 and ga.degree()==1
   aa=-ga[0]/ga[1]
   if lab in (4,'old1'):
    assert aa==old
    continue
   assert aa not in (0,1,2) and aa*aa-6*aa+10!=0
   if lab in (14,25):
    assert b0.derivative()(aa)!=0
    assert all(b0.gcd(at(w,1)).monic()==ga.monic() for w in W)

   h0,h1=at(A0p,2,aa),at(A1p,2,aa)
   gh=h0.gcd(h1)
   if lab==25:
    assert h0.degree()==h1.degree()==1 and gh.degree()==0
    continue
   assert h0.degree()==2 or h1.degree()==2
   assert gh.degree()==1
   hh=-gh[0]/gh[1]
   if lab==14:
    assert hh==aa*aa
    continue
   assert lab==23 and hh!=0 and hh!=aa*aa
   ee=2+2*(aa-1)*hh/aa**2
   Q2=4-2*ee+hh
   assert Q2!=0

   qr=z*z-ee*z+hh;q20=Q2
   def sc(w):
    direct=sum((F(mr(v))*tt**i*aa**j*hh**k for (i,j,k,l),v in w.to_dict().items()if l==0),F(0))
    out=at(w,2,aa)(hh)
    assert w.degrees()[3]==0 and direct==out
    return out
   ga0=sc(Gden)
   assert ga0!=0
   ell=sc(Gnum)/(ga0*hh)
   tenth(F,Z0,z,tt,aa,qr,ell,False)
 assert counts=={4:4,'drop':5,'old1':5,14:14,23:23,25:25}
 print('Clean-first: exact exceptional lifts and 23 regular forward tenth slots excluded at 1609.',flush=True)

def raw_first():
 from flint import fmpq_mpoly_ctx,fmpq
 C=fmpq_mpoly_ctx.get(('t','a','x'));t,a,x=C.gens();o=C.constant(0);one=C.constant(1)
 def D(y):return sum((b*y**i for i,b in enumerate([-1,20,-120,300,-330,132])),o)
 def dv(f,g):
  q,r=divmod(f,g);assert r==0;return q
 def cf(f,j,i):
  return C.from_dict({tuple(0 if k==j else n for k,n in enumerate(a)):c for a,c in f.to_dict().items()if a[j]==i})
 D2=D(2*t);Fa=D(t*a);A2=a*a-6*a+10;T=3*a*a-15*a+20;k=-3*D2/4
 vD=32*(a-1)*Fa-a**4*A2*D2
 vN=-a*a*A2*(16*Fa-a**3*T*D2)
 qD=(5*a-6)*vN+(a*a*(a-2)**2-4*a*(a-1))*vD
 qN=-4*a*(a-1)*(a-2)**2*vD
 hN=-4*a*(a-1)*(a*a*vD-2*vN)
 eN=2*qD+(hN-qN)/2
 L=lambda x:D(t)*(2-x)-D2*(x-1)/4
 f=x*x*(2-x);WH=x*x*(x-1)*(3*x-7)/3
 J=dv(D(t*x)-k*WH-f*L(x),(x-1)*(x-2))
 j0,j1,j2,j3=[cf(J,2,i)for i in range(4)]
 lD=vN*(a-1)*(a-2)
 lN=vD*(Fa-D2*a**3*T/16)-vN*(L(a)+k*(14-3*a*a-3*a)/12)
 A0=lD*(j0*qD*qD-j2*hN*qD-j3*eN*hN)-lN*hN*(eN-2*qD)
 A1=lD*(j1*qD*qD+j2*eN*qD+j3*(eN*eN-hN*qD))-lN*(2*eN*qD-eN*eN+hN*qD)
 guard=t*a*(a-1)*(a-2)*A2*D2*vD*vN*qD
 B=[]
 for v in (A0,A1):
  assert v!=0
  g=v.gcd(guard**6)
  p=dv(v,g)
  B.append(p)

 G=B[0].resultant(B[1],'a')
 Z=G
 for w in (t,D2,40*t*t-12*t+1):
  while (q:=Z.gcd(w)).degrees()!=(0,0,0):Z=dv(Z,q)
 Z=dv(Z,Z.gcd(Z.derivative('t')))

 assert G.degrees()==(478,0,0) and Z.degrees()==(171,0,0)
 parts=Z.factor()[1]
 assert sorted(q.degrees()[0]for q,m in parts)==[4,5,5,5,8,15,34,40,55]
 assert all(m==1 for _,m in parts)

 C1=fmpq_mpoly_ctx.get(('X','V'))
 xx,vv=C1.gens()
 ff=xx*xx*(2-xx)
 base_plus=-6*xx*xx+2*xx**3+fmpq(7,2)*vv+fmpq(5,2)*(xx**4+(xx-1)*vv/5)
 assert base_plus.compose(xx,ff)==2*xx**4
 assert base_plus.compose(C1.constant(2),C1.constant(-4))==16
 assert base_plus.compose(C1.constant(0),vv)==3*vv
 driver_rebate= fmpq(5,4)*(xx-2)*(vv-ff)
 assert -base_plus.compose(C1.constant(0),vv)-2*driver_rebate.compose(C1.constant(0),vv)==2*vv

 from itertools import combinations
 from flint import fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
 prime=1697
 assert all(prime%j!=0 for j in range(2,42))
 U=fmpz_mod_poly_ctx(prime)
 def mr(a):return int(a.numerator)*pow(int(a.denominator),-1,prime)%prime
 def uv(q):
  d=q.to_dict()
  return U([mr(d.get((j,0,0),fmpq(0)))for j in range(q.degrees()[0]+1)])
 qmod=uv(Z)
 assert qmod.degree()==171 and qmod.gcd(qmod.derivative()).degree()==0 and qmod(0)!=0
 print('Exact zero-clock donor coefficient, raw-first outer degree 478 and guarded squarefree degree 171.',flush=True)

 counts={}
 for exact,_ in parts:
  ne=exact.degrees()[0]
  lab=ne
  if ne==5:
   lab='drop2' if cf(B[0],1,19)%exact==0 else ('drop1' if cf(B[0],1,20)%exact==0 else 'old1')
  if lab==8:
   s0=6600*t**4-3960*t**3+804*t*t-54*t+1
   P8=s0*s0+60*t*t*(6*t-1)**2
   assert P8%exact==0 and s0.compose(C.constant(0),a,x)!=0 and s0.compose(C.constant(fmpq(1,6)),a,x)!=0
   counts[lab]=8
   continue
  if lab in(4,'old1'):
   old=2 if lab==4 else 1
   assert all(F.compose(t,C.constant(old),x)%exact==0 and F.derivative('a').compose(t,C.constant(old),x)%exact==0 for F in B)
  if lab in ('drop1','drop2'):
   pd=(19,20) if lab=='drop1' else (18,19)
   assert all(cf(F,1,i)%exact==0 for F,j in zip(B,pd) for i in range(j+1,F.degrees()[1]+1))
  if lab in(15,34,40):
   virtual=qD if lab in(15,40) else a*a*qD-a*eN+hN
   assert B[0].resultant(virtual,'a')%exact==0
  fp=uv(exact)
  assert fp.degree()==ne
  for f,m in fp.factor()[1]:
   assert m==1
   F=fq_default_ctx(modulus=f,var='s',check_modulus=False)
   Z0=fq_default_poly_ctx(F)
   z,ts=Z0.gen(),F.gen()
   assert ts!=0 and Z0([F(int(c))for c in f.coeffs()])(ts)==0
   tp=[ts**i for i in range(21)]
   def at(P):
    ar=[F(0)for _ in range(P.degrees()[1]+1)]
    for(j,k,l),c in P.to_dict().items():
     ar[k]+=F(mr(c))*tp[j]
    return Z0(ar)
   b0,b1=map(at,B)
   g=b0.gcd(b1)
   counts[lab]=counts.get(lab,0)+f.degree()
   if lab in('drop1','drop2'):
    assert (b0.degree(),b1.degree())==pd and g.degree()==0
    continue
   assert b0.degree()==20 and b1.degree()==21
   if lab in(4,'old1'):
    assert g.monic()==(z-old)**2
    continue
   assert g.degree()==1
   aa=-g[0]/g[1]
   if lab in(15,34,40):
    assert b0.gcd(at(virtual)).monic()==g.monic() and b0.derivative()(aa)!=0
    continue

   assert lab==55 and aa not in(0,1,2)
   def sc(w):
    direct=sum((F(mr(v))*ts**i*aa**j for (i,j,k),v in w.to_dict().items()if k==0),F(0))
    out=at(w)(aa)
    assert w.degrees()[2]==0 and direct==out
    return out
   qd,hh,ee,q2=map(sc,(qD,hN,eN,qN))
   assert qd!=0 and q2!=0

   q20=q2/qd; qr=z*z-(ee/qd)*z+hh/qd
   vn0,vd0,ld0,ln0=map(sc,(vN,vD,lD,lN))
   assert vn0!=0 and vd0!=0 and ld0!=0
   ell=ln0/ld0
   tenth(F,Z0,z,ts,aa,qr,ell,True,vn0/vd0)
 assert counts=={4:4,'old1':5,'drop1':5,'drop2':5,8:8,15:15,34:34,40:40,55:55}
 print('Raw-first: exact zero-clock and exceptional lifts, and 55 regular forward tenth slots excluded at 1697.',flush=True)

clean_first()
raw_first()
print('Both actual tenth statuses fail: the raw/clean first deflated leaders have degrees 2 and 5.',flush=True)
