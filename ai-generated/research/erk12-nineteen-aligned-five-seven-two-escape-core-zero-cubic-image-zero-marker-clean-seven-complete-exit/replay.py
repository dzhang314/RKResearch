#!/usr/bin/env python3
import sympy as sp

def symbolic():
 S,r,y,k=sp.symbols('S r y k')
 x,v=sp.symbols('x v')
 Q=sp.Rational
 X=[1,2,2,S,S]
 V=[1,-4,0,S*S*(2-S),0]
 W=[0,0,-Q(4,3),S*S*(S-1)*(3*S-7)/3,-S**3*(3*S*S-15*S+20)/12]
 base=lambda x,v:sp.Matrix([x,x*x,x**3,v,x**4+Q(1,5)*(x-1)*v])
 rhs=lambda x,v:sp.Matrix([Q(1,2)*(x*x-v),Q(1,3)*(x**3-v),Q(1,4)*(x**4+(x-2)*v),(1-x)*v,Q(1,5)*(x**5+v*(x*x+x-3))])
 Vraw=lambda x:x*x*(2-x)+(x-1)*(x-S)*((x-2)*k-4/(2-S))
 J=lambda x:(x-1)*(x-2)*(x-S)
 Mi=sp.Matrix.hstack(*(base(a,b)for a,b in zip(X,V))).inv()
 wc=sp.Matrix([[(a-1)*v for a,v in zip(X,V)]])*Mi
 W0=lambda x,v:sp.cancel((wc*rhs(x,v))[0])
 Ns=[];Es=[]
 for i,(f,fr) in enumerate(zip(([x**5 for x in X],[x*x*v for x,v in zip(X,V)],W),
                              (r**5,r*r*Vraw(r),W0(r,Vraw(r))))):
  fc=sp.Matrix([f])*Mi
  sf=lambda a:Q(1,6)*a**6 if i==0 else 0
  F=lambda a,v:sp.cancel((fc*rhs(a,v))[0]-sf(a))
  L2=F(2,0)/W[2];LS=F(S,0)/W[4]
  L=lambda a:sp.cancel(((S-a)*L2+(a-2)*LS)/(S-2))
  pi=sp.interpolate([(a,sp.cancel((F(a,b)-w*L(a))/b))for a,b,w in zip((1,2,S),(1,-4,V[3]),(0,0,W[3]))],x)
  D=sp.cancel((F(x,Vraw(x))-W0(x,Vraw(x))*L(x)-Vraw(x)*pi)/J(x))
  assert all(z not in sp.denom(D).free_symbols for z in [x,k])

  assert all(sp.cancel(sp.Poly(D,k).nth(1).subs(x,a))==0 for a in (2,S))
  N=sp.cancel((D.subs(x,y)*Vraw(r)-D.subs(x,r)*Vraw(y))/(y-r))
  E=sp.cancel((fr-(fc*base(r,Vraw(r)))[0]-((r-1)*Vraw(r)-(wc*base(r,Vraw(r)))[0])*L(y))/J(r))
  assert all(z not in sp.denom(N).free_symbols for z in [r,y,k])
  assert all(z not in sp.denom(E).free_symbols for z in [r,y,k])
  assert sp.degree(N,y)<=2 and sp.degree(N,k)<=2 and sp.degree(E,y)<=1 and sp.degree(E,k)<=1

  assert all(sp.cancel(sp.Poly(E,k).nth(1).subs(r,a))==0 for a in (2,S))
  assert sp.degree(sp.Poly(E,y).nth(1),r)<=1
  Ns.append(N);Es.append(E)

 mu=sp.cancel(Ns[0].subs(r,0)/Vraw(0))
 assert sp.denom(mu).free_symbols.isdisjoint({y,k})
 assert sp.degree(mu,y)<=2 and sp.degree(mu,k)<=1
 assert sp.cancel(Es[0].subs(r,0))==0
 assert sp.cancel(sp.Poly(mu,k).nth(1)/((y-2)*(y-S))).free_symbols.isdisjoint({y,k})
 for (i,j),a in zip(((0,1),(0,2),(1,2)),(-1,-1,6)):
  M=sp.cancel(Ns[i]*Es[j]-Ns[j]*Es[i])
  assert sp.cancel(M.subs(r,0)-a*Vraw(0)**2*mu)==0
  assert sp.cancel(M.subs(y,r).subs(r,S))==0
 print('symbolic: exact old-status, origin and repeated-S identities')
symbolic()

from math import prod
from itertools import permutations
from flint import fmpz_mod_poly_ctx, fmpz_mod_mpoly_ctx, nmod_mat, fq_default_ctx, fq_default_poly_ctx

from collections import Counter
stats=Counter()
prime=1697
Cp=fmpz_mod_poly_ctx(prime)
labels=sorted(int(x)for x,_ in Cp([-1,20,-120,300,-330,132]).roots())
pairs=list(permutations(labels,2))

def solve(c5,c7):
 C=fmpz_mod_mpoly_ctx.get(("r","y","k"),ordering='degrevlex',modulus=prime)
 r,y,k=C.gens()
 iv=lambda x:pow(int(x)%prime,-1,prime)
 dot=lambda a,b:sum(x*y for x,y in zip(a,b))
 div=lambda A,B:divmod(A,B)[0] if divmod(A,B)[1]==0 else (_ for _ in ()).throw(Exception(('nonzero rem',A.degrees(),B.degrees())))
 S=2*c7*iv(c5)%prime
 assert S not in [0,1,2] and (3*S*S-15*S+20)%prime!=0
 X=[1,2,2,S,S];V=[1,-4,0,S*S*(2-S)%prime,0]
 W=[0,0,-4*iv(3)%prime,S*S*(S-1)*(3*S-7)*iv(3)%prime,-S**3*(3*S*S-15*S+20)*iv(12)%prime]
 base=lambda x,v:[x,x*x,x**3,v,x**4+(x-1)*v*iv(5)]
 rhs=lambda x,v:[(x*x-v)*iv(2),(x**3-v)*iv(3),(x**4+(x-2)*v)*iv(4),(1-x)*v,(x**5+v*(x*x+x-3))*iv(5)]
 old=[base(x,v)for x,v in zip(X,V)]
 M=nmod_mat([[b[i]for b in old]for i in range(5)],prime)
 assert M.det()!=0 and V[3]!=0 and W[2]!=0 and W[4]!=0
 Mi=M.inv()
 fit=lambda row:[sum(row[i]*int(Mi[i,j]) for i in range(5))%prime for j in range(5)]
 u=[(x-1)*v for x,v in zip(X,V)]
 ff=[[x**5 for x in X],[x*x*v for x,v in zip(X,V)],W]
 wc=fit(u); fs=[fit(f)for f in ff]
 Vraw=lambda x:x*x*(2-x)+(x-1)*(x-S)*((x-2)*k-4*iv(2-S))
 j=lambda x:(x-1)*(x-2)*(x-S)
 Vr=Vraw(r);Vy=Vraw(y)
 wr=dot(wc,rhs(r,Vr))
 Ns=[];Es=[]; DL=[]; Ldirect=[]
 for i,(f,fr)in enumerate(zip(fs,[r**5,r*r*Vr,wr])):
  scalar=lambda z:z**6*iv(6) if i==0 else 0
  w2,ws=W[2],W[4]
  L2=(dot(f,rhs(2,0))-scalar(2))*iv(w2)%prime
  LS=(dot(f,rhs(S,0))-scalar(S))*iv(ws)%prime
  L=lambda z:((S-z)*L2+(z-2)*LS)*iv(S-2)
  Ldirect.append(L(y))
  q2=0
  for a,v,w0 in zip((1,2,S),(1,-4,V[3]),(0,0,W[3])):
   val=(dot(f,rhs(a,v))-scalar(a)-w0*L(a))*iv(v)%prime
   q2+=val*prod((y-b)*iv(a-b)for b in (1,2,S)if a!=b)
  FD=lambda x: div(dot(f,rhs(x,Vraw(x)))-scalar(x)-dot(wc,rhs(x,Vraw(x)))*L(x)-Vraw(x)*(q2 if x==y else q2.compose(r,r,k)),j(x))
  rr=FD(r);yy=FD(y)
  Ns.append(div(yy*Vr-rr*Vy,y-r))
  Es.append(div(fr-dot(f,base(r,Vr))-((r-1)*Vr-dot(wc,base(r,Vr)))*L(y),j(r)))
  DL.append(dot(f,rhs(y,0))-scalar(y)-dot(wc,rhs(y,0))*L(y))

 WD=div((r-1)*Vr-dot(wc,base(r,Vr)),j(r))
 M0=lambda x: x*(132*x**5-330*x**4+300*x**3-120*x*x+20*x-1)
 t=c5*iv(2)%prime
 b0=int(M0(t))*iv(S-1)%prime
 assert b0!=0
 SF=lambda x:div(M0(t*x),(x-2)*(x-S))
 mark=div((y-1)*SF(r)*Vy-(r-1)*SF(y)*Vr-b0*(y-r)*Vr*Vy,(y-r)*(r-1)*(y-1))
 minors=[]
 for i,jj in [(0,1),(0,2),(1,2)]:
  minors.append(Ns[i]*Es[jj]-Ns[jj]*Es[i])
 assert mark.degrees()==(2,2,2)
 assert all(q0.degrees()==(4,3,3) and max(i+j for i,j,l in q0.to_dict())<=6 for q0 in minors)
 A=Vraw(r).compose(r,y,C.constant(0)); B=Vraw(y).compose(r,y,C.constant(0))
 G=div(A*j(y)-B*j(r),y-r)
 assert G.to_dict().get((2,2,0),0)!=0 and G.compose(C.constant(0),y,C.constant(0)).degrees()[1]==2
 R0=[mark.resultant(mm,'k')for mm in minors]
 assert all(q0.degrees()==(14,12,0) and max(i+j for i,j,l in q0.to_dict())==24 for q0 in R0)
 gcut=r**2*(r-2)**2*(r-S)**2*y*(y-2)*(y-S)*G
 rs=[div(r0,gcut) for r0 in R0]
 assert all(q0.degrees()==(6,7,0) and max(i+j for i,j,l in q0.to_dict())<=11 and q0.to_dict().get((6,5,0),0)!=0 for q0 in rs)
 # Explicit origin quadratic and local unit factors.
 z0=div(SF(y),b0*y); k2n=div(z0-B,y-1); k2d=(y-2)*(y-S)
 v0=Vraw(r).compose(C.constant(0),y,k)
 k00=-int(v0.to_dict().get((0,0,0),0))*iv(v0.to_dict().get((0,0,1),0))%prime
 delta=-SF(y)+b0*y*Vraw(y).compose(r,y,C.constant(k00))
 assert delta.degrees()[1]==4
 rel=div(Ns[0].compose(C.constant(0),y,k),v0)
 q2=div(sum((int(v)*y**j*k2n**l*k2d**(1-l)for (i,j,l),v in rel.to_dict().items()),C.constant(0)),k2d)
 assert q2.degrees()==(0,2,0) and q2.gcd(delta*y*(y-1)*k2d*G.compose(C.constant(0),y,C.constant(0))).degrees()==(0,0,0)
 assert q2.gcd(q2.derivative('y')).degrees()==(0,0,0)
 for p0 in rs:
  pzero=p0.compose(C.constant(0),y,C.constant(0))
  assert pzero.degrees()==(0,6,0)
  assert divmod(pzero,q2)[1]==0 and pzero.derivative('y').gcd(q2).degrees()==(0,0,0)
  for a,b,e in [(2,S,2),(S,2,2),(S,S,1)]:
   loc=p0.compose(C.constant(a),y,C.constant(0))
   assert divmod(loc,(y-b)**e)[1]==0 and divmod(loc,(y-b)**(e+1))[1]!=0
 ab=[rs[i].resultant(rs[j],"y")for i,j in [(0,1),(0,2),(1,2)]]
 assert all(q0.degrees()==(80,0,0)for q0 in ab)
 cut=r**3*(r-2)**4*(r-S)**5
 ab=[div(q0,cut)for q0 in ab]
 assert all(q0.degrees()==(68,0,0)for q0 in ab)
 gh=ab[0].gcd(ab[1]).gcd(ab[2])
 assert gh.degrees()==(12,0,0)
 assert gh.gcd(gh.derivative('r')*r*(r-1)*(r-2)*(r-S)).degrees()==(0,0,0)
 hz=lambda f: Cp([int(f.to_dict().get((i,0,0),0))for i in range(f.degrees()[0]+1)])
 for rf,mul in hz(gh).factor()[1]:
  K=fq_default_ctx(modulus=rf,var='j'); z=K.gen()
  py=fq_default_poly_ctx(K)
  es=[]
  for g in rs:
   es.append(py([sum((K(int(a))*z**i for (i,j,l),a in g.to_dict().items()if j==j0),K(0))for j0 in range(8)]))
  g0=es[0].gcd(es[1]).gcd(es[2]); degs=[e.degree()for e in es]
  assert mul==1 and z not in [0,1,2,S]
  assert g0.degree()==1 and max(degs)==7,(c5,c7,rf,degs,g0)
  y0=-g0[0]/g0[1]
  def ev(g,a=z,b=y0,c=K(0)):
   return sum((K(int(v))*a**i*b**j*c**l for (i,j,l),v in g.to_dict().items()),K(0))
  def evK(g):
   return py([sum((K(int(a))*z**i*y0**j for (i,j,ll),a in g.to_dict().items()if ll==l),K(0))for l in range(g.degrees()[2]+1)])
  yp1=evK(mark)
  hh=yp1
  for x1 in minors:hh=hh.gcd(evK(x1))
  assert yp1.degree()==2 and hh.degree()==1 and y0 not in [0,1,2,S]
  assert ev(SF(r))!=0 and ev(SF(y))!=0 and ev(G)!=0
  k0=-hh[0]/hh[1]
  vr=ev(Vr,z,y0,k0)
  ee=[ev(f,z,y0,k0) for f in Es]
  assert vr!=0 and ev(Vy,z,y0,k0)!=0 and any(f!=0 for f in ee)
  i0=next(i for i in range(3)if ee[i]!=0)
  tau0=ev(Ns[i0],z,y0,k0)/(vr*ee[i0])
  wx=ev(WD,z,y0,k0)
  # Recompute the divided difference with z10 in the receiver slot.
  ua=py.gen()
  varx=lambda d,cr: py([sum((K(int(v))*cr**j*k0**k for (i,j,k),v in d.to_dict().items()if i==i0),K(0))for i0 in range(d.degrees()[0]+1)])
  for t10 in [0]+labels:
   cr=K(2*t10*iv(c5)%prime)
   E1=[ev(f,z,cr,k0)for f in Es]
   E2=[]
   for i,p0 in enumerate(Es):
    p1=varx(p0,cr)
    E2.append((p1(y0)-p1(z))/(y0-z)if y0!=z else p1.derivative()(z))
   E2[2]-=tau0*wx
   D=[ev(f,z,cr,k0)for f in DL]
   cross=lambda a,b:[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]]
   h=cross(E1,E2)
   ok=(any(v!=0 for v in h)if t10 in [0,c5,c7]else dot(h,D)!=0)
   stats[(z==y0,t10 in [0,c5,c7],ok)]+=rf.degree()
   # Independent original-row verification: use full paid input columns
   # and the actual three inputs including the driver. Rebate only as
   # row elimination in the actual matrix with these original columns.
   VV=varx(Vr,cr)
   bb=base(ua,VV); gg=rhs(cr,K(0)); driver=(ua-1)*VV
   WW=dot(wc,rhs(ua,VV))
   actual=[ua**5,ua**2*VV,WW]
   Ls=[ev(l,z,cr,k0)for l in Ldirect]
   DM=[[py([K(a)])for a in b]+[d,py([v])]for b,d,v in zip(zip(*old),bb,gg)]
   for ii,(ft,ell,gg0) in enumerate(zip(actual,Ls,[cr**6*iv(6),K(0),K(0)])):
    DM.append([py([K(a)-ell*K(b)])for a,b in zip(ff[ii],u)]+[ft-ell*driver,py([gg0])])
   for col in range(5):
    piv=next(i for i in range(col,5)if DM[i][col]!=0)
    DM[col],DM[piv]=DM[piv],DM[col]
    den=DM[col][col][0]
    for ii in range(col+1,8):
     w=DM[ii][col][0]/den
     DM[ii]=[a-w*b for a,b in zip(DM[ii],DM[col])]
     assert DM[ii][col]==0
   RR=[div(row[5],(ua-1)*(ua-2)*(ua-S))for row in DM[5:]]
   C1=[p(z)for p in RR]
   C2=[(p(y0)-p(z))/(y0-z) if y0!=z else p.derivative()(z)for p in RR]
   C2[2]-=tau0*wx
   rhs2=[row[6][0]for row in DM[5:]]
   assert E1==C1 and E2==C2 and D==[-v for v in rhs2]
   assert ok,(c5,c7,z,y0,t10)

assert labels==[216,337,849,1361,1482] and len(pairs)==20
for c5,c7 in pairs:solve(c5,c7)
assert dict(stats)=={(True,True,True):600,(True,False,True):600,(False,True,True):120,(False,False,True):120}
print('20 fixed-label pairs: bidegree-(14,12), total degree 24 first-stage bounds and exact old-projection guards')
print('60 degree-80 projected resultants, deflated to 68; 20 degree-12 residue gcds')
print('240 nonold residue triples; all 1440 replayed original clean-tenth rank tests pass')
