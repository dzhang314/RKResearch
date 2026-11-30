from arith import *
from collections import Counter
from flint import fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx
from pathlib import Path
def sixth(p,v,Q,g,s,u,q0,q1):
 F=Q.base_field();Z=Q.gen();a=F(2+2*v);b=F(2-2*v);ha=(a-1)/2;hb=(b-1)/2;one=F(1);zero=F(0);y=(3*s-1)/2;x=1-g;c=x-g*u;d=x-2*g*u;h=lambda z:(6-18*z+9*z*z-z**3)/8;hs=h(s);delta=hs*(s-a);L=Q([1,-20,90,-140,70]);W=Q([sum(L[j]/(j-i) for j in range(i+1,5)) for i in range(4)])
 pole=-q0/q1;lp=L(pole);eta=-W(pole)/lp;nu=(W(pole)*L.derivative()(pole)-W.derivative()(pole)*lp)/(lp*lp);mm=[nu,eta+pole*nu]
 for j in range(8):mm.append(1/F(j+1)+2*pole*mm[-1]-pole**2*mm[-2])
 D6=(Z-g*a)*(Z-g*s)*(Z-g*y)*(Z-x)*(Z-c)*(Z-d);cs=D6.coeffs();m0,m1,m2,m3=[sum((c*mm[j+i] for i,c in enumerate(cs)),zero) for j in range(4)]
 U=(m1*m3-m2*m2)+(m1*m2-m0*m3)*g*Z+(m0*m2-m1*m1)*g*g*Z**2
 p0=s-1-2*hs;p1=s*s/2-s-2*hs;xa=(b*p0-p1)/(b-a);xb=p0-xa;tv=s**3-s**4/4+2*hs+xa*a**3+xb*b**3;av=hs+xa*ha+xb*hb
 qt=(a**3-a**4/4+2*ha)/ha;MT=delta*qt+(tv-qt*hs)*(Z-a);MA=delta+(av-hs)*(Z-a);qn=q0+q1*g*Z;C=ha*qn(a)*L(g*Z)/L(g*a)
 M0=delta*(qn*(Z-1)-2*C);M1=delta*(qn*(Z*Z/2-Z)-2*C);M2=delta*(qn*(Z**3/3-Z*Z)-4*C/3);M3=delta*qn*(Z**4/4-Z**3)+(MT-2*delta)*C
 F3=(Z-a)*(Z-b)*(Z-s);HH=(6-18*Z+9*Z*Z-Z**3+F3)/8
 A=(MA-delta)*C-sum((z*m for z,m in zip(HH.coeffs(),[M0,M1,M2])),Q([]));V=sum((z*m for z,m in zip(F3.coeffs(),[M0,M1,M2,M3])),Q([]))
 G=F3(y)*qn(y)*A+(HH(y)*qn(y)-C(y))*V;rem,r=divmod(G,(Z-a)*(Z-s)*(Z-y));assert r.is_zero();return U,G,rem
def fres(A,B):
 K=A.context().base_field();m=A.degree();n=B.degree()
 if m<0 or n<0:return K(0)
 if n==0:return B[0]**m
 if m<n:return (-1)**(m*n)*fres(B,A)
 v=A%B
 if v.is_zero():return K(0)
 return (-1)**(m*n)*B[n]**(m-v.degree())*fres(B,v)
def redpair(A,p,v):
 def r(q):return nmod_poly([int(z.p)*pow(int(z.q),-1,p) for z in q.coeffs()],p)
 return r(A[0])+2*v*r(A[1])
def monic(g):return g/g.leading_coefficient()
def run(p,v,R1,pi,C0,Rg,Jqy):
 E,T,F,(q0,q1,pegs)=geom(p,v);u,g,s=E.context().gens();x=1-g;a=(2+2*v)%p;b=(2-2*v)%p;y=(3*s-1)*pow(2,-1,p);Cs=nmod_mpoly_ctx.get(('g','s'),p);cw=lambda z:Cs.from_dict({tuple(map(int,k)):int(a) for k,a in z.to_dict().items()});pres=lambda f:Cs.from_dict({(k,i):int(w) for (j,k,i),w in f.to_dict().items()});ec=pres(E);rc=cw(R1[0])+2*v*cw(R1[1]);assert rc.degrees()==(167,67);proj=ec.resultant(rc,1);to1=lambda z:nmod_poly([int(z.to_dict().get((i,0),0)) for i in range(z.degrees()[0]+1)],p);rs=to1(proj);PP,cf,rg,jq=[redpair(z,p,v) for z in (pi,C0,Rg,Jqy)];assert (PP.degree(),cf.degree(),rg.degree(),jq.degree())==(1103,20,1003,41) and monic(PP)==monic(rs) and PP==cf**5*rg and rg.gcd(cf)==1
 target=pres(q0+q1*g*y);assert monic(jq)==monic(to1(ec.resultant(target,1))) and jq%cf==0*jq
 C3=E.context();rc0=C3.from_dict({(0,k,i):int(w) for (k,i),w in rc.to_dict().items()});cn=monic(cf);G=monic(rg);assert cn.gcd(cn.derivative())==G.gcd(G.derivative())==1
 def pack(f):
  rows=[[[] for i in range(f.degrees()[2]+1)] for j in range(f.degrees()[0]+1)]
  for (j,k,i),w in f.to_dict().items():
   while len(rows[j][i])<=k:rows[j][i].append(0)
   rows[j][i][k]=int(w)
  return [[nmod_poly(z,p) for z in row] for row in rows]
 def sp(f,K,ft):return [[K([int(x) for x in (q%ft).coeffs()]) for q in row] for row in f]
 pe,pr,pt,pf,pq0,pq1,pyq=[pack(t) for t in (E,rc0,T,F,q0,q1,q0+q1*g*y)];crows=[];rows=[]
 for exc,hg in [(True,cn),(False,G)]:
  for ft,j in hg.factor()[1]:
   K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,ft.coeffs()))));Q=fq_default_poly_ctx(K);Z=Q.gen();g0=K.gen() if ft.degree()>1 else K(-int(ft[0]));ev=lambda z:sp(z,K,ft);ee,rr=Q(ev(pe)[0]),Q(ev(pr)[0]);ds=ee.gcd(rr);assert ee.degree()==5 and rr.degree()==67 and ds.degree()==j==1;s0=-ds[0]/ds[1];sh=Z-s0;v0=ee[5]*rr[67]*fres(ee//sh,rr//sh);assert not v0.is_zero()
   if exc:
    z=Q(ev(pyq)[0]);assert ee.gcd(z)==sh;v0*=ee.derivative()(s0)*fres(ee//sh,z//sh);assert not v0.is_zero();crows.append((ft,int(v0.norm())));continue
   at=lambda z:Q([Q(m)(s0) for m in ev(z)]);tt,ff=at(pt),at(pf);du=tt.gcd(ff);assert (tt.degree(),ff.degree(),du.degree())==(5,9,1);u0=-du[0]/du[1];uh=Z-u0;v0*=tt[5]*ff[9]*fres(tt//uh,ff//uh)
   k0=at(pq0)[0];k1=at(pq1)[0];aa=K(a);bb=K(b);y0=(3*s0-1)/2;x0=1-g0;c=x0-g0*u0;d=x0-2*g0*u0;q=lambda z:k0+k1*z;L=lambda z:1-20*z+90*z*z-140*z**3+70*z**4;sites=[g0*aa,g0*s0,g0*y0,x0,c,d];guards=[g0,u0,k1,L(-k0/k1),s0-aa,s0-bb,y0-aa,y0-s0,(6-18*s0+9*s0*s0-s0**3)/8,L(g0*aa),L(g0*s0),L(x0),1+2*u0-u0*u0,-2+u0+4*u0*u0-u0**3,4*u0**3-12*u0*u0+3*u0+2]+[q(z) for z in sites]+[sites[i]-sites[j] for i in range(6) for j in range(i)];vv=K(1)
   for z in guards:vv*=z
   U,full,cut=sixth(p,v,Q,g0,s0,u0,k0,k1);assert (U.degree(),full.degree(),cut.degree())==(2,5,2) and U.gcd(full)==U.gcd(cut)==1;sr=U[2]*fres(U,full);assert not (v0*vv*sr).is_zero();rows.append((ft,int((v0*vv*sr).norm())))
 assert sum(h.degree() for h,z in crows)==20 and sum(h.degree() for h,z in rows)==1003;print('true fifth pole lift, two finite chronological gcds and full sixth resultant',p,v,20,1003,flush=True);return cn,crows,G,rows
