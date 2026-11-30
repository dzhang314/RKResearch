from geometry import *
from flint import fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx
from collections import Counter
def pack(f,p):
 d=f.to_dict();T=[[[] for j in range(f.degrees()[2]+1)] for i in range(f.degrees()[0]+1)]
 for (k,i,j),w in d.items():
  while len(T[k][j])<=i:T[k][j].append(0)
  T[k][j][i]=int(w)
 return [[nmod_poly(z,p) for z in row] for row in T]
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
def scan(p,v,slot,Xp,Xj):
 zz=calc(p,v,slot);zz0=lambda z:zz[z];D,N,R,E,V,Kc,F=map(zz0,('D','N','R','E','V','K','F'));q0,q1,n,d,hs,a,sg,gg=map(zz0,('q0','q1','n','d','hs','a','s','g'));guards=zz['guards'];ds=zz['ds'];pack0=lambda z:pack(z,p);dq,nq,eq,aq,kq,fq,hh,nw,dw,pp,qq=map(pack0,(D,N,E,V,Kc,F,hs,n,d,q0,q1));a0=int(a.leading_coefficient());sc=lambda z:int(conv(p,v,h.expr(z)).leading_coefficient());A0,B0,m0,h01,h02=map(sc,ds[:5]);hc=list(map(sc,ds[-1]));ROW={k:pack0(z) for k,z in guards.items()};sf=R//R.gcd(R.derivative());raw=Counter();obs=Counter();other=Counter();RR=rpair(Xp,p,v);jj=rpair(Xj,p,v);pp0=zz['U'](zz['guards']['pole']);Jt=zz['dd'].resultant(pp0,1);JD=Jt.to_dict();J=nmod_poly([int(JD.get((i,0),0)) for i in range(Jt.degrees()[0]+1)],p);assert RR.degree()==599 and jj.degree()==J.degree()==284 and monic(RR)==monic(R) and monic(jj)==monic(J);ledger={'pole':[],'noFifth':[],'trueSixth':[]}
 for ft,j in R.factor()[1]:
  K,Q,g=ffgen(p,ft);Z=Q.gen();ev=lambda d:sevals(d,K,ft);sp=lambda z:Q(ev(z)[0]);de,nd=sp(dq),sp(nq);c0=de.gcd(nd);raw[(j,de.degree(),nd.degree(),c0.degree())]+=ft.degree()
  assert (de.degree(),nd.degree(),c0.degree())==(7,19,1);c0mon=Z+c0[0]/c0[1];v0=de[7]*nd[19]*fres(de//c0mon,nd//c0mon);assert not v0.is_zero()
  s=-c0[0]/c0[1];yp=lambda z:Q([Q(q)(s) for q in ev(z)]);tt,aa,kk,fn=map(yp,(eq,aq,kq,fq));yy=tt.gcd(aa).gcd(kk).gcd(fn);omega_d,omega_n,qp0,qp1=map(lambda z:yp(z)[0],(dw,nw,pp,qq));forbidden=[k for k,z in ROW.items() if yp(z)[0].is_zero()];obs[(j,yy.degree(),tuple(forbidden),tt.degree(),aa.degree(),kk.degree(),fn.degree())]+=ft.degree()
  if forbidden:
   po=sp(ROW['pole']);rank=de.gcd(po);assert rank==c0 and set(forbidden)=={'pole','radq'};v0*=de.derivative()(s)*fres(de//c0mon,po//c0mon);assert not v0.is_zero();ledger['pole'].append((ft,int(v0.norm())))
  if yy.degree()==0:
   assert not forbidden and tt.degree()==3;v0*=tt[3]*hunit([tt,aa,kk,fn],yy);assert not v0.is_zero();ledger['noFifth'].append((ft,int(v0.norm())))
  if yy.degree()!=1 or forbidden:continue
  y=-yy[0]/yy[1];A,B,m,ha,hb=map(K,(A0,B0,m0,h01,h02));a=K(a0);q=lambda z:qp0+qp1*z;leg=lambda z:1-20*z+90*z*z-140*z**3+70*z**4
  hs=yp(hh)[0];ht=ha if slot==0 else hb;o=omega_n/omega_d;t=1-2*g;x=1-g;qb=q(t)**2-qp1*qp1*o;pegs=[g*a,g*s,g*y,x];gaps=[y-a,y-s,q(g*y),qb,2*g*g-o,o,o-g*g]+[z-w for i,z in enumerate(pegs) for w in pegs[:i]]+[(z-t)**2-o for z in pegs];bl=[i for i,z in enumerate(gaps) if z.is_zero()]
  assert not bl and yy.degree()==1 and tt.degree()==3;v0*=tt[3]*hunit([tt,aa,kk,fn],yy)
  for z in gaps+[yp(z)[0] for z in ROW.values()]:v0*=z
  assert not v0.is_zero()
  L=Q([1,-20,90,-140,70]);W=Q([sum(L[j]/(j-i) for j in range(i+1,5)) for i in range(4)]);r=-qp0/qp1;lp=L(r);eta=-W(r)/lp;nu=(W(r)*L.derivative()(r)-W.derivative()(r)*lp)/(lp*lp);mm=[nu,eta+r*nu]
  for i in range(8):mm.append(1/K(i+1)+2*r*mm[-1]-r*r*mm[-2])
  D6=(Z-g*a)*(Z-g*s)*(Z-g*y)*(Z-x)*((Z-t)**2-o);cs=D6.coeffs();m0_,m1,m2,m3=[sum((w*mm[j+i] for i,w in enumerate(cs)),K(0)) for j in range(4)]
  U=(m1*m3-m2*m2)+(m1*m2-m0_*m3)*g*Z+(m0_*m2-m1*m1)*g*g*Z**2
  delta=hs*(s-a);u0=s-1-2*hs;u1=s*s/2-s-2*hs;va=(B*u0-u1)/(B-A);vb=u0-va;ta=s**3-s**4/4+2*hs+va*A**3+vb*B**3;av=hs+va*ha+vb*hb;qt=(a**3-a**4/4+2*ht+(m*A**3 if slot else 0))/ht;qa=(hb+m*ha)/hb if slot else K(1);MT=delta*qt+(ta-qt*hs)*(Z-a);MA=delta*qa+(av-qa*hs)*(Z-a);qn=qp0+qp1*g*Z;C=ht*qn(a)*L(g*Z)/L(g*a)
  M0=delta*(qn*(Z-1)-2*C);M1=delta*(qn*(Z*Z/2-Z)-2*C);M2=delta*(qn*(Z**3/3-Z*Z)-4*C/3);M3=delta*qn*(Z**4/4-Z**3)+(MT-2*delta)*C
  F3=(Z-A)*(Z-B)*(Z-s);HH=Q(hc)-hc[-1]*F3;AA=(MA-delta)*C-sum((z*M for z,M in zip(HH.coeffs(),[M0,M1,M2])),Q([]));VV=sum((z*M for z,M in zip(F3.coeffs(),[M0,M1,M2,M3])),Q([]));G=F3(y)*qn(y)*AA+(HH(y)*qn(y)-C(y))*VV;cut,rem=divmod(G,(Z-a)*(Z-s)*(Z-y));other[('sixth',U.degree(),G.degree(),U.gcd(G).degree(),rem.degree())]+=ft.degree();assert (U.degree(),G.degree(),U.gcd(G).degree(),rem.degree())==(2,5,0,-1) and U.gcd(cut)==1;v0*=fres(U,G)*U[2];assert not v0.is_zero();ledger['trueSixth'].append((ft,int(v0.norm())))
 print('four cubic rank/finite bases',p,v,slot,raw,flush=True);print('fifth common gcd and head/rear boundaries',obs,flush=True);print('actual missing-sixth tests',other,flush=True)
 assert [sum(ft.degree() for ft,z in ledger[k]) for k in ('pole','noFifth','trueSixth')]==[60,48,459];return monic(sf),ledger
