from pathlib import Path
import sys
R=Path(__file__).resolve().parent.parent;sys.path.insert(0,str(R/'sdirk-eight-silent-one-eight-reverse-vanish'))
import eight_constant as e
from flint import nmod_poly,fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx
from math import lcm,prod
from itertools import combinations
from collections import Counter
def pv(a,z):
 w=z*0
 for v in list(a)[::-1]:w=w*z+v
 return w
def det(M):
 if len(M)==1:return M[0][0]
 return sum(((-1)**j*z*det([r[:j]+r[j+1:] for r in M[1:]]) for j,z in enumerate(M[0])),M[0][0]*0)
def fres(A,B):
 K=A.context().base_field();m,n=A.degree(),B.degree()
 if m<0 or n<0:return K(0)
 if n==0:return B[0]**m
 if m<n:return (-1)**(m*n)*fres(B,A)
 r=A%B
 return K(0) if r.is_zero() else (-1)**(m*n)*B[n]**(m-r.degree())*fres(B,r)
def check(p,v,front,rear):
 l=[1,-20,90,-140,70];ml=nmod_poly(l,p)/70;nodes=[int(a) for a,k in ml.roots()];assert len(nodes)==4;w0=nmod_poly([sum(int(ml[j])*pow(j-i,-1,p) for j in range(i+1,5)) for i in range(4)],p);facet=Counter();counts=Counter();items=[]
 for MG in e.gamma_factors(front):
  S,data=e.exact_gap(front,MG,rear)
  if len(S)<=1:
   assert front and rear and S;continue
  # A fourth contact is the true cubic H4, here required to equal the quartic profile.
  g0_,A_,B_,m_,ha_,hb_,q_,x_=data;Jq=g0_.ctx
  hw=[e.cv(Jq,c) for c in e.pol(e.h4(front),lambda x:x)];leg=[Jq(c)*g0_**i for i,c in enumerate(l)];fourth=e.add(leg,e.sc(hw,-q_));padded=e.nodal([A_,B_]);f4,rm=e.qr(fourth,padded);assert not rm and len(f4)==3;f4=e.sc(f4,f4[-1].inv())
  rv=e.Bfield(nmod_poly([0,1],p),p,v);gm=rv.cast(e.Epoly(MG));assert gm.degree()==4 and gm.gcd(gm.derivative())==1
  for ft,df in gm.factor()[1]:
   witness=1
   d0=ft.degree();K0=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,ft.coeffs()))));Q0=fq_default_poly_ctx(K0);g0=K0.gen() if d0>1 else K0(-int(ft[0]));Z=Q0.gen();cc=lambda a:pv(list(map(int,rv.cast(a.v).coeffs())),g0)
   g,A,B,m,ha,hb,q,x=map(cc,data);assert g==g0
   def phi(y):return -(y**3/3-y*y-(A+B)*(y*y/2-y)+A*B*(y-1))/(-4*K0(1)/3+2*(A+B)-2*A*B)
   S4=pv(l,g*Z)-phi(Z)*q;S4,rem=divmod(S4,(Z-A)*(Z-B));assert rem.is_zero() and S4.degree()==2 and S4/S4[2]==Q0(list(map(cc,f4)))
   T=Q0([cc(a) for a in S]);assert T.degree()==len(S)-1
   for (fs,ms),(fu,mu) in __import__('itertools').product(S4.factor()[1],T.factor()[1]):
    ds,du=fs.degree(),fu.degree();assert ms==mu==1;dg=d0*lcm(ds,du)
    if dg==d0:K=K0;Q=Q0;trans=lambda a:a
    else:
     K=fq_default_ctx(p,dg,var='z');Q=fq_default_poly_ctx(K);gs=Q(list(map(int,ft.coeffs()))).roots();assert len(gs)==d0;gg=gs[0][0];trans=lambda a:pv(list(map(int,a.to_list())),gg)
    ss=Q([trans(z) for z in fs.coeffs()]).roots();uu=Q([trans(z) for z in fu.coeffs()]).roots();assert len(ss)==ds and len(uu)==du;gg,aa,bb,mm,hh,ii,qq,xx=map(trans,(g,A,B,m,ha,hb,q,x));L=Q(l);Z=Q.gen();o=K(0);one=K(1);leg=lambda z:pv(l,z);khs=lambda z:leg(gg*z)/qq
    deg0=d0
    for s,es in ss:
     for u,eu in uu:
      c=xx-gg*u;d=xx-gg*(2-u if rear else 2*u);pegs=[gg*aa,gg*bb,gg*s,xx,c,d]; ng=sum(leg(x).is_zero() for x in pegs);coll=tuple((i,j) for i,a in enumerate(pegs) for j,b in enumerate(pegs[:i]) if a==b);facet[coll,ng]+=d0
      assert not coll
      rho=lambda z:(z-c)*(1+2*u-u*u)*leg(xx)+(xx-z)*leg(c);G=Q([1]);W=Q(list(map(int,w0.coeffs())))
      for z in pegs:G*=Z-z
      # The forward quartic is smooth, but the nodal right multiplier has a new free affine T.
      Zq=Q.gen();kb=1+2*u-u*u;H=-2+u+4*u*u-u**3;J=2+3*u-12*u*u+4*u**3;Y=(1-Zq)/gg
      if rear:
       wr=5*kb+4-(kb+4)*Y;vr=Y**3-9*Y**2+18*Y-6
      else:
       a0=2*u*u*(u-1);a1=-2*u*(u-2)*(2*u-1);a2=(u-2)*(u-1)**2
       wr=(3*H-a2*(1+kb))*(Y-1)-kb*(3*a1/2+2*a2);vr=3*a0*(Y-1)+a1*(3*Y*Y/2-3*Y)+a2*(Y**3-3*Y*Y)
      raw=(kb*(xx-c))*wr*leg(Zq)-kb*vr*rho(Zq);M2,rm=divmod(raw,(Zq-xx)*(Zq-c)*(Zq-d));assert rm.is_zero() and M2.degree()<=2
      rows=[];rb=[]
      for t_ in nodes:
       t=K(t_);vv=G(t)*W(t)*(t-gg*Zq);rs=Q([rho(t)]);rows.append([vv,t*vv,rs,t*rs]);rb.append(-t*t*vv)
      dd=det(rows);Dzero=det([[rb[j] if i==0 else a0 for i,a0 in enumerate(row)] for j,row in enumerate(rows)]);d1=det([[rb[j] if i==1 else a0 for i,a0 in enumerate(row)] for j,row in enumerate(rows)])
      f0,f1,f2=(M2[i] for i in range(3));test=(dd*f0-Dzero*f2)**2-(dd*f1-d1*f2)*(d1*f0-Dzero*f1)
      sh=khs(s);hh5=khs(Z);qtc=[aa**3-aa**4/4+2*hh,bb**3-bb**4/4+2*ii+mm*aa**3];qac=[hh,ii+mm*hh]
      def cells(y,hy,tar):
       M0=y-1-2*hy;M1=y*y/2-y-2*hy;M2=y**3/3-y*y-4*hy/3
       if len(tar)==2:rr=(bb*M0-M1)/(bb-aa);ww=[rr,M0-rr]
       else:
        ww=[]
        for j,t in enumerate(tar):
         a,b=[r for i,r in enumerate(tar) if i!=j];ww.append((M2-(a+b)*M1+a*b*M0)/((t-a)*(t-b)))
       tu=y**3-y**4/4+2*hy+sum((r*t**3 for r,t in zip(ww,tar)),0*hy);au=hy+sum((r*h for r,h in zip(ww,[hh,ii,sh])),0*hy);return tu,au
      ts,as_=cells(s,sh,[aa,bb]);ty,ay=cells(Z,hh5,[aa,bb,s]);mrows=[[hh,aa*hh,qtc[0],qac[0]],[ii,bb*ii,qtc[1],qac[1]],[sh,s*sh,ts,as_],[hh5,Z*hh5,ty,ay]];E=det([[Q([w]) if i<3 else w for w in r] for i,r in enumerate(mrows)]);PP,rm=divmod(E,(Z-aa)*(Z-bb)*(Z-s));assert rm.is_zero() and PP.degree()==2;rr=PP.gcd(test);assert (PP.degree(),test.degree(),rr.degree(),M2.degree())==(2,4,0,2);zkey=PP[2]*test[4]*fres(PP,test)*gg*qq*kb*(xx-c);assert not zkey.is_zero();witness=witness*int(zkey.norm())%p;deb=(PP.degree(),test.degree(),rr.degree(),M2.degree(),dd.degree());counts[deb]+=deg0
      if rr.degree()>0:print('surviving conditional finite fiber',p,v,front,rear,deb,flush=True)
   assert witness;items.append((ft,witness))
 print('smooth quartic/free affine T nine-site literal seventh feasibility',p,v,front,rear,sorted(counts.items()),flush=True);assert sum(counts.values())=={(True,True):0,(True,False):40,(False,True):16,(False,False):32}[front,rear];return gm if items else None,items
