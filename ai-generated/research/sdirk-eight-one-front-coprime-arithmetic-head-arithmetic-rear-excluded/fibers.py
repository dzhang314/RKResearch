from geometry import *
from flint import fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx
from collections import Counter
def ffgen(p,ft):
 K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,ft.coeffs()))));Q=fq_default_poly_ctx(K);g=K.gen() if ft.degree()>1 else K(-int(ft[0]));return K,Q,g
def sevals(f,K,ft):return [[K([int(x) for x in (q%ft).coeffs()]) for q in row] for row in f]
def fres(A,B):
 k=A.context().base_field();m=A.degree();n=B.degree()
 if m<0 or n<0:return k(0)
 if n==0:return B[0]**m
 if m<n:return (-1)**(m*n)*fres(B,A)
 r=A%B
 if r.is_zero():return k(0)
 return (-1)**(m*n)*B[n]**(m-r.degree())*fres(B,r)
def hunit(Gs,h):
 # All listed polynomials, including an identically zero nodal y-cubic, are admitted.
 k=Gs[0].context().base_field();v=k(1);terms=[f//h for f in Gs if not f.is_zero()];g=terms[0]
 for z in terms[1:]:
  q=g.gcd(z);v*=fres(g//q,z//q);g=q
 assert g.degree()==0 and not v.is_zero();return v
def rpair(z,p,v):
 def rd(f):return nmod_poly([int(c.p)*pow(int(c.q),-1,p) for c in f.coeffs()],p)
 return rd(z[0])+2*v*rd(z[1])
def monic(z):return z/z.leading_coefficient()
def pack(f,p):
 cs=f.to_dict();out={}
 for key,w in cs.items():
  if len(key)==4:u,y,i,s=key
  else:u,i,s=key;y=0
  d=(int(u),int(y),int(s));l=out.setdefault(d,[])
  while len(l)<=i:l.append(0)
  l[i]=int(w)
 return {d:nmod_poly(q,p) for d,q in out.items()}
def sroot(z,K,Q,ft):
 ds={s:K([int(w) for w in (c%ft).coeffs()]) for (u,y,s),c in z.items()};return Q([ds.get(i,K(0)) for i in range(max(ds)+1)])
def fg(z,K,ft,s):
 S=[s**i for i in range(1+max(j for m,n,j in z))];d={}
 for (u,y,i),p in z.items():a=K([int(w) for w in (p%ft).coeffs()]);d[u,y]=d.get((u,y),K(0))+a*S[i]
 return d
def yy(z,Q):return Q([z.get((0,i),Q.base_field()(0)) for i in range(1+max(s for u,s in z))])
def uu(z,Q,y):return Q([sum((w*y**j for (h,j),w in z.items() if h==i),Q.base_field()(0)) for i in range(max(u for u,s in z)+1)])
def scan(p,v,slot,Xp,Xj,inner):
 ZD=ar(p,v,slot);P=ZD['raw'];g,s,u,y=ZD['g'],ZD['s'],ZD['u'],ZD['Y'];a=ZD['a'];ds=ZD['ds'];a0=int(a.leading_coefficient());sc=lambda z:int(ZD['cv'](h.expr(z)).leading_coefficient());A0,B0,m0,ha0,hb0=map(sc,ds[:5]);hc=list(map(sc,ds[-1]));x=1-g;gs=ZD['ff'].copy();gs.update({'q1':ZD['q1'],'s-b':s-(B0 if slot==0 else A0),'ax':g*a-x,'sx':g*s-x});guards={k:pack(z,p) for k,z in gs.items()};B,Nb,ep,ap,kp,fu,tu,qn0,qn1=map(lambda k:pack(ZD[k],p),('D','R','E','V','K','F','T','q0','q1'));mon=lambda z:z/z.leading_coefficient()
 def rd(A):return nmod_poly(list(map(int,A[0].coeffs())),p)+2*v*nmod_poly(list(map(int,A[1].coeffs())),p)
 pp,jj=map(rd,(Xp,Xj));D0=ZD['dd'];up=ZD['hard'](ZD['soft'](ZD['ff']['pole']));J=D0.resultant(up,1);ja=J.to_dict();J=nmod_poly([int(ja.get((i,0),0)) for i in range(J.degrees()[0]+1)],p);assert pp.degree()==P.degree()==2373 and mon(pp)==mon(P) and jj.degree()==J.degree()==284 and mon(J)==mon(jj)
 C2=D0.context()
 def cast(f):return C2.from_dict({m:int(w)%p for m,w in f.to_dict().items()})
 ri=cast(inner[0])+2*v*cast(inner[1]);rr=ZD['rr'];assert ri.degrees()==rr.degrees()==(207,77) and ri*rr.leading_coefficient()==rr*ri.leading_coefficient()
 ledger={k:[] for k in ('pole','noRear','twoFifths','trueSixth')};ssum=Counter();ysum=Counter();usum=Counter();sixes=Counter()
 for ft,mult in P.factor()[1]:
  K,Q,g0=ffgen(p,ft);Z=Q.gen();DD,RR=[sroot(z,K,Q,ft) for z in (B,Nb)];zg=DD.gcd(RR);zs=zg//zg.gcd(zg.derivative());assert (DD.degree(),RR.degree(),zs.degree())==(7,77,1);s0=-zs[0]/zs[1];ssum[mult,zg.degree()]+=ft.degree();vx=DD[7]*RR[77]*fres(DD//zg,RR//zg);assert not vx.is_zero();fr=lambda z:fg(z,K,ft,s0);vals={k:fr(z)[0,0] for k,z in guards.items()};bad=[k for k,z in vals.items() if z.is_zero()]
  if bad:
   assert bad==['pole'] and zg.degree()==1 and mult==5;UP=sroot(guards['pole'],K,Q,ft);assert jj%ft==0 and DD.gcd(UP)==zs;vx*=DD.derivative()(s0)*fres(DD//zs,UP//zs);assert not vx.is_zero();ledger['pole'].append((ft,int(vx.norm())));continue
  for z in vals.values():vx*=z
  E,V,KK=[yy(fr(z),Q) for z in (ep,ap,kp)];cy=E.gcd(V).gcd(KK);ysum[mult,zg.degree(),cy.degree()]+=ft.degree();assert E.degree()==3;vx*=E[3]*hunit([E,V,KK],cy);TS=uu(fr(tu),Q,K(0));assert TS.degree()==5;vx*=TS[5];FC=fr(fu)
  if cy.degree()==2:
   assert mult==10 and zg.degree()==2 and cy.gcd(cy.derivative())==1;ri=Q([]);basis=Q([1])
   for j in range(16):
    z=K(j);F=uu(FC,Q,z);a0_=K(0) if F.is_zero() else fres(TS,F)*TS[5]**(9-F.degree());ri+=basis*((a0_-ri(z))/basis(z));basis*=Z-z
   assert ri.degree()==15 and cy.gcd(ri)==1;vx*=fres(cy,ri);assert not vx.is_zero();ledger['twoFifths'].append((ft,int(vx.norm())));continue
  assert zg.degree()==cy.degree()==1;y0=-cy[0]/cy[1];F=uu(FC,Q,y0);gg=TS.gcd(F);assert F.degree()==9;vx*=F[9]*fres(TS//gg,F//gg);usum[mult,TS.degree(),F.degree(),gg.degree()]+=ft.degree()
  if gg.degree()==0:
   assert mult==5 and not vx.is_zero();ledger['noRear'].append((ft,int(vx.norm())));continue
  assert mult==1 and gg.degree()==1
  u0=-gg[0]/gg[1];ak,bk,m,ha,hb=map(K,(A0,B0,m0,ha0,hb0));aa=K(a0);hh=ha if slot==0 else hb;g=g0;s=s0;y=y0;x=1-g;t9=x-g*u0;t8=x-2*g*u0;pa=fr(qn0)[0,0];pb=fr(qn1)[0,0];q=lambda w:pa+pb*w;L=Q([1,-20,90,-140,70]);hs=sum((c*s**i for i,c in enumerate(hc)),K(0));sites=[g*aa,g*s,g*y,x,t9,t8];fl=[u0,1+2*u0-u0*u0,-2+u0+4*u0*u0-u0**3,4*u0**3-12*u0*u0+3*u0+2,y-aa,y-s]+[q(i) for i in sites]+[z-i for n,z in enumerate(sites) for i in sites[:n]];bad=tuple(i for i,z in enumerate(fl) if z.is_zero());assert not bad
  for z in fl:vx*=z
  W=Q([sum(L[j]/(j-i) for j in range(i+1,5)) for i in range(4)]);rr=-pa/pb;ll=L(rr);eta=-W(rr)/ll;nu=(W(rr)*L.derivative()(rr)-W.derivative()(rr)*ll)/(ll*ll);mm=[nu,eta+rr*nu]
  for i in range(8):mm.append(1/K(i+1)+2*rr*mm[-1]-rr*rr*mm[-2])
  G=Q([1])
  for z in sites:G*=Z-z
  cs=G.coeffs();m0_,m1,m2,m3=[sum((w*mm[i+j] for i,w in enumerate(cs)),K(0)) for j in range(4)];U=(m1*m3-m2*m2)+(m1*m2-m0_*m3)*g*Z+(m0_*m2-m1*m1)*g*g*Z**2
  de=hs*(s-aa);v0=s-1-2*hs;v1=s*s/2-s-2*hs;va=(bk*v0-v1)/(bk-ak);vb=v0-va;st=s**3-s**4/4+2*hs+va*ak**3+vb*bk**3;sa=hs+va*ha+vb*hb;qt=(aa**3-aa**4/4+2*hh+(m*ak**3 if slot else 0))/hh;qa=(hb+m*ha)/hb if slot else K(1);T=de*qt+(st-hs*qt)*(Z-aa);V=de*qa+(sa-hs*qa)*(Z-aa);qn=pa+pb*g*Z;C=hh*qn(aa)*L(g*Z)/L(g*aa);M0=de*(qn*(Z-1)-2*C);M1=de*(qn*(Z**2/2-Z)-2*C);M2=de*(qn*(Z**3/3-Z**2)-4*C/3);M3=de*qn*(Z**4/4-Z**3)+(T-2*de)*C
  F3=(Z-ak)*(Z-bk)*(Z-s);H2=Q(hc)-hc[-1]*F3;Av=(V-de)*C-sum((z*M for z,M in zip(H2.coeffs(),[M0,M1,M2])),Q([]));Vr=sum((z*M for z,M in zip(F3.coeffs(),[M0,M1,M2,M3])),Q([]));G=F3(y)*qn(y)*Av+(H2(y)*qn(y)-C(y))*Vr;cut,rem=divmod(G,(Z-aa)*(Z-s)*(Z-y));assert (U.degree(),G.degree(),U.gcd(G).degree(),rem.degree())==(2,5,0,-1) and U.gcd(cut)==1;vx*=U[2]*fres(U,G);assert not vx.is_zero();sixes[U.degree(),G.degree(),U.gcd(G).degree()]+=ft.degree();ledger['trueSixth'].append((ft,int(vx.norm())))
 print('complete diagonal/fourth, physical fifth/rear degrees',p,v,slot,sorted(ssum.items()),sorted(ysum.items()),sorted(usum.items()),flush=True);print('full signed inverse quadratic vs actual quintic',sorted(sixes.items()),flush=True)
 assert [sum(f.degree() for f,z in ledger[k]) for k in ('pole','noRear','twoFifths','trueSixth')]==[60,16,32,1673];return mon(P//P.gcd(P.derivative())),ledger
