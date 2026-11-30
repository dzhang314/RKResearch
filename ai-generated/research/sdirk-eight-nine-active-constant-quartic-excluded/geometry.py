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
    for s,es in ss:
     for u,eu in uu:
      c=xx-gg*u;d=xx-gg*(2-u if rear else 2*u);pegs=[gg*aa,gg*bb,gg*s,xx,c,d]; ng=sum(leg(x).is_zero() for x in pegs);coll=tuple((i,j) for i,a in enumerate(pegs) for j,b in enumerate(pegs[:i]) if a==b);facet[coll,ng]+=d0
      assert not coll
      rho=lambda z:(z-c)*(1+2*u-u*u)*leg(xx)+(xx-z)*leg(c);G=Q([1]);W=Q(list(map(int,w0.coeffs())))
      for z in pegs:G*=Z-z
      # Four values at true Gauss nodes; missing monic cubic, with unknown common multiplier.
      rows=[[G(z),z*G(z),z*z*G(z),rho(z)/W(z)] for z in map(K,nodes)];rb=[-z**3*G(z) for z in map(K,nodes)];d0_=det(rows)
      assert not d0_.is_zero()
      us=[det([[r[j] if j!=i else b for j in range(4)] for r,b in zip(rows,rb)])/d0_ for i in range(4)];U=us[0]+us[1]*gg*Z+us[2]*gg*gg*Z*Z+gg**3*Z**3
      sh=khs(s);hh5=khs(Z);qtc=[aa**3-aa**4/4+2*hh,bb**3-bb**4/4+2*ii+mm*aa**3];qac=[hh,ii+mm*hh]
      def cells(y,hy,tar):
       M0=y-1-2*hy;M1=y*y/2-y-2*hy;M2=y**3/3-y*y-4*hy/3
       if len(tar)==2:rr=(bb*M0-M1)/(bb-aa);ww=[rr,M0-rr]
       else:
        ww=[]
        for j,t in enumerate(tar):
         a,b=[r for i,r in enumerate(tar) if i!=j];ww.append((M2-(a+b)*M1+a*b*M0)/((t-a)*(t-b)))
       tu=y**3-y**4/4+2*hy+sum((r*t**3 for r,t in zip(ww,tar)),0*hy);au=hy+sum((r*h for r,h in zip(ww,[hh,ii,sh])),0*hy);return tu,au
      ts,as_=cells(s,sh,[aa,bb]);ty,ay=cells(Z,hh5,[aa,bb,s]);mrows=[[hh,aa*hh,qtc[0],qac[0]],[ii,bb*ii,qtc[1],qac[1]],[sh,s*sh,ts,as_],[hh5,Z*hh5,ty,ay]];E=det([[Q([w]) if i<3 else w for w in r] for i,r in enumerate(mrows)]);ree=U.gcd(E)
      assert (U.degree(),E.degree(),ree.degree())==(3,5,0)
      z=d0_*gg*qq*U[3]*E[5]*fres(U,E)*prod((a-b for j,a in enumerate(pegs) for b in pegs[:j]),start=one);assert not z.is_zero();witness=witness*int(z.norm())%p
      counts['fifth',ng,U.degree(),E.degree(),ree.degree()]+=d0
   assert witness;items.append((ft,witness))
 print('nine-active six-pegs and cubic-missing/fifth-rank',p,v,front,rear,sorted(facet.items()),sorted(counts.items()),flush=True)
 cnt=sum(counts.values());assert cnt=={(True,True):0,(True,False):40,(False,True):16,(False,False):32}[front,rear];return gm if items else None,items
