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
from variable_gamma import G as GX
from functools import lru_cache
@lru_cache(None)
def head(front):
 A,B,m=e.ends(front,1);a,b=(A-1)/2,(B-1-m)/2
 def L(z):return -1+30*z-210*z**2+560*z**3-630*z**4+252*z**5
 D=(L(GX*B)*a-L(GX*A)*b).monic();facts=D.factor_list()[1];assert D.degree()==5 and sum(q.degree()*m for q,m in facts)==5;return tuple(q.monic() for q,m in facts)
@lru_cache(None)
def exact(front,M,rear):
 K=e.ExField(e.Epoly(M));g=K(e.E(e.P([0,1])));A,B,m=[e.cv(K,q) for q in e.ends(front,1)];ha,hb=(A-1)/2,(B-1-m)/2;L=list(map(K,(-1,30,-210,560,-630,252)));q=e.ev(L,g*A)/ha;assert g and q and q==e.ev(L,g*B)/hb;x=1-g;u=[K(0),K(1)];k=list(map(K,(1,2,-1)));c=[x,-g];d=[x-2*g,g] if rear else [x,-2*g];lc,ld,lx=e.subst(L,c),e.subst(L,d),e.ev(L,x)
 if rear:F=e.sum_poly([e.mul([K(2),K(-1)],lc),e.sc(e.mul(u,ld),-1),e.sc(e.mul(k,[K(-2),K(2)]),lx)])
 else:
  H=list(map(K,(-2,1,4,-1)));J=list(map(K,(2,3,-12,4)));F=e.sum_poly([e.mul(H,ld),e.sc(e.mul(J,lc),2),e.sc(e.mul(k,J),-lx)])
 pegs=[[g*A],[g*B],[x],c,d];guards=[u,k]
 for i,z in enumerate(pegs):
  for r in pegs[:i]:
   diff=e.add(z,e.sc(r,-1))
   if not diff:return [],(g,A,B,m,ha,hb,q,x)
   guards.append(diff)
 assert F;T=e.mon(e.guarded(F,guards));assert T;print('original quintic diagonal component / paid rear',front,M.degree(),rear,len(T)-1,flush=True);return T,(g,A,B,m,ha,hb,q,x)
def check(p,v,front,rear):
 l=[-1,30,-210,560,-630,252];facet=Counter();counts=Counter();items=[]
 for MG in head(front):
  S,data=exact(front,MG,rear)
  if len(S)<=1:
   assert front and rear and S;continue
  # A fourth contact is the true cubic H4, here required to equal the quartic profile.
  g0_,A_,B_,m_,ha_,hb_,q_,x_=data;Jq=g0_.ctx
  hw=[e.cv(Jq,c) for c in e.pol(e.h4(front),lambda x:x)];leg=[Jq(c)*g0_**i for i,c in enumerate(l)];fourth=e.add(leg,e.sc(hw,-q_));padded=e.nodal([A_,B_]);f4,rm=e.qr(fourth,padded);assert not rm and len(f4)==4;f4=e.sc(f4,f4[-1].inv())
  rv=e.Bfield(nmod_poly([0,1],p),p,v);gm=rv.cast(e.Epoly(MG));assert gm.degree()==MG.degree() and gm.gcd(gm.derivative())==1
  for ft,df in gm.factor()[1]:
   witness=1
   d0=ft.degree();K0=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,ft.coeffs()))));Q0=fq_default_poly_ctx(K0);g0=K0.gen() if d0>1 else K0(-int(ft[0]));Z=Q0.gen();cc=lambda a:pv(list(map(int,rv.cast(a.v).coeffs())),g0)
   g,A,B,m,ha,hb,q,x=map(cc,data);assert g==g0
   def phi(y):return -(y**3/3-y*y-(A+B)*(y*y/2-y)+A*B*(y-1))/(-4*K0(1)/3+2*(A+B)-2*A*B)
   S4=pv(l,g*Z)-phi(Z)*q;S4,rem=divmod(S4,(Z-A)*(Z-B));assert rem.is_zero() and S4.degree()==3 and S4/S4[3]==Q0(list(map(cc,f4)))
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
      rho=lambda z:(z-c)*(1+2*u-u*u)*leg(xx)+(xx-z)*leg(c);G=Q([1])
      for z in pegs:G*=Z-z
      ell=L/L[5];W=Q([sum(ell[j]/(j-i) for j in range(i+1,6)) for i in range(5)]);ww,inv,_=W.xgcd(ell);assert ww==1;rho0=(Z-c)*(1+2*u-u*u)*leg(xx)+(xx-Z)*leg(c);vv=(rho0*inv)%ell
      cols=[(G*Z**i)%ell for i in range(4)]+[vv];R0=det([[P[j] for P in cols] for j in range(5)]);assert not R0.is_zero();z=R0*gg*qq*prod((a-b for j,a in enumerate(pegs) for b in pegs[:j]),start=one);assert not z.is_zero();witness=witness*int(z.norm())%p;counts['five coefficient rows',ng]+=d0
   assert witness;items.append((ft,witness))
 print('nine-active quintic six pegs and five coefficient rows',p,v,front,rear,sorted(facet.items()),sorted(counts.items()),flush=True)
 cnt=sum(counts.values());assert cnt=={(True,True):0,(True,False):90,(False,True):30,(False,False):75}[front,rear];return prod((ft for ft,z in items),start=nmod_poly([1],p)) if items else None,items
