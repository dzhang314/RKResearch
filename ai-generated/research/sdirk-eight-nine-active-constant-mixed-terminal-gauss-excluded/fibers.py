"""Independent direct head and rear laws, degree-nine scalar interpolation at six physical pegs, and literal fifth taps."""
from flint import nmod_poly,fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx
from math import lcm,prod
from flint import nmod_mpoly_ctx

from itertools import product
from collections import Counter
def hor(cs,z):
 y=z*0
 for c in list(cs)[::-1]:y=y*z+c
 return y
def solve(M):
 M=[r[:] for r in M];n=len(M)
 for i in range(n):
  j=next(j for j in range(i,n) if not M[j][i].is_zero());M[i],M[j]=M[j],M[i];d=M[i][i];M[i]=[a/d for a in M[i]]
  for j in range(n):
   if j!=i:c=M[j][i];M[j]=[a-c*b for a,b in zip(M[j],M[i])]
 return [r[-1] for r in M]
def branches(p,K,Q,P,state,n):
 for f,m in P.factor()[1]:
  d=f.degree();assert m>=1
  if d==1:yield K,Q,-f[0]/f[1],state,n;continue
  K1=fq_default_ctx(p,int(K.degree())*d,var='z');Q1=fq_default_poly_ctx(K1);zb=Q1(list(map(int,K.modulus().coeffs()))).roots();assert len(zb)==K.degree();q=zb[-1][0];cv=lambda z:hor(list(map(int,z.to_list())),q);roots=Q1([cv(c) for c in f.coeffs()]).roots();assert len(roots)==d;yield K1,Q1,roots[0][0],list(map(cv,state)),n*d
from geometry import pilot
import original as source
from itertools import combinations
def deter(M):
 if len(M)==1:return M[0][0]
 return sum(((-1)**i*c*deter([r[:i]+r[i+1:] for r in M[1:]]) for i,c in enumerate(M[0])),M[0][0]*0)
def fres(A,B):
 K=A.context().base_field();m,n=A.degree(),B.degree()
 if min(m,n)<0:return K(0)
 if n==0:return B[0]**m
 if m<n:return (-1)**(m*n)*fres(B,A)
 r=A%B
 return K(0) if r.is_zero() else (-1)**(m*n)*B[n]**(m-r.degree())*fres(B,r)
def ctl(p,v,front,rear,ig):
 D=pilot(p,v,front,rear,ig);Y=pilot(p,v,front,rear,ig,True);t0=D['T'];f0=D['F'];fd=Y['F'];g,A,B,m,xi,ha,hb,bt0,bt1,b0a,b1a=[D[k] for k in ('g','A','B','m','xi','ha','hb','bt0','bt1','b0a','b1a')];den,num=D['Den'],D['Num'];slope=D['slope'];counts=Counter();gaps=Counter();hits=Counter();pivs=Counter();cut=Counter();ledger=[];C=D['C']
 def reduce(Z):
  dd={}
  for (i,j,k),q in Z.to_dict().items():h=(i,j);dd[h]=(dd.get(h,0)+int(q.p)*pow(int(q.q),-1,p)*pow((xi+v)%p,k,p))%p
  return C.from_dict(dd)
 def prop(a,b):return a.degrees()==b.degrees() and a*b.leading_coefficient()==b*a.leading_coefficient()
 assert all(prop(x,reduce(y)) for x,y in zip((t0,f0,fd,den,num,slope),source.chart(front,rear)));P0=t0.resultant(f0,0);P1=P0 if rear else D['div'](P0,slope);assert prop(P1,reduce(source.projection(front,rear)));z=P1.to_dict();P=nmod_poly([int(z.get((0,i),0)) for i in range(P1.degrees()[1]+1)],p);assert P.degree()==(27 if rear else 56)
 def packed(M):
  z={}
  for (i,j),w in M.to_dict().items():D0=z.setdefault(i,{});D0[j]=int(w)
  return [nmod_poly([z.get(i,{}).get(j,0) for j in range(M.degrees()[1]+1)],p) for i in range(M.degrees()[0]+1)]
 T,F,FD,De,Nu=map(packed,(t0,f0,fd,den,num));assert De[0].gcd(Nu[0])==1
 for ft,mul0 in P.factor()[1]:
  n=ft.degree();KF=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,ft.coeffs()))));U=fq_default_poly_ctx(KF);s0=KF.gen() if n>1 else KF(-int(ft[0]));at=lambda z:U([KF(list(map(int,(f%ft).coeffs()))) for f in z]);T0=at(T);F0=at(F);F1=at(FD);q=T0.gcd(F0).gcd(F1);assert T0.degree()==(2 if rear else 6) and q.gcd(q.derivative())==1;loc=T0[T0.degree()];witness=int(loc.norm())%p;counts[mul0,T0.degree(),F0.degree(),q.degree()]+=n
  dd,nn=at(De)[0],at(Nu)[0];fs=(dd.is_zero(),nn.is_zero(),s0==A,s0==B,g*s0==1-g);gaps[fs]+=n
  assert not any(fs);witness=witness*int((dd*nn).norm())%p
  for K,Q,u,vs,n1 in branches(p,KF,U,q,[s0,nn/dd],n):
   s,e=vs;Z=Q.gen();gg,ak,bk,mm,hh,ii,o0,o1,bs0,bs1,ix=map(K,(g,A,B,m,ha,hb,b0a,b1a,bt0,bt1,xi));xx=1-gg;zero=K(0);one=K(1);L=Q([1,-20,90,-140,70]);l3=Q([-1,12,-30,20]);lp=L//(Z-ix);h=lambda y:(o0+(y-ak)*bs0)*hor(L.coeffs(),gg*y)+e*(hor(l3.coeffs(),gg*y)-(o1+(y-ak)*bs1)*hor(L.coeffs(),gg*y));c=xx-gg*u;d=xx-gg*(2-u if rear else 2*u);k=1+2*u-u*u;H=-2+u+4*u*u-u**3;J=2+3*u-12*u*u+4*u**3;hhx,hhc=h(xx/gg),h(c/gg);sites=[gg*ak,gg*bk,gg*s,c,d];rawsites=[ix]+sites
   shape=tuple((j,k0) for j,x in enumerate(rawsites) for k0,y in enumerate(rawsites[:j]) if x==y);ggs=tuple(j for j,q in enumerate(rawsites) if L(q).is_zero());other=tuple(j for j,z in enumerate([k,u,one if rear else H,one if rear else J]) if z.is_zero());hits[shape,ggs,other]+=n1
   assert not shape and not other
   rho=lambda X:((X-c)*k*hhx+(xx-X)*hhc)/(k*(xx-c));RR=[h(ak),h(bk),h(s),k,k if rear else -k*J];PP=[rho(t) for t in sites[:3]]+[one,one if rear else H];rows=[[r*z**i for i in range(3)]+[-lp(z)*pp,-r*z**3] for r,z,pp in zip(RR,sites,PP)];sol=None
   for js in combinations(range(5),4):
    try:sol=solve([rows[j] for j in js]);break
    except StopIteration:pass
   assert sol is not None
   assert all(sum((a*b for a,b in zip(sol,r)),zero)==r[-1] for r in rows)
   p3=Q(sol[:3]+[one]);D8=h(Z/gg)*p3-sol[3]*lp*rho(Z);G5=prod([Z-z for z in sites],start=Q([1]));Q3,rem=divmod(D8,G5);pivs['retained',rem.degree()]+=n1
   assert rem.is_zero()
   U3=hor(Q3.coeffs(),gg*Z);th=ak**3-ak**4/4+2*hh;ti=bk**3-bk**4/4+2*ii+mm*ak**3;Jh=hh;Ji=ii+mm*hh;hs=h(s)
   def read(y,H,xs,Hs):
    nn=len(xs);M=[y-1-2*H,y*y/2-y-2*H,y**3/3-y*y-4*H/3];ts=solve([[z**j for z in xs]+[M[j]] for j in range(nn)]);r=y**3-y**4/4+2*H+sum((t*z**3 for t,z in zip(ts,xs)),zero);c=H+sum((t*h for t,h in zip(ts,Hs)),zero)
    def ex(w,l,r):return hh*ii*(bk-ak)*w-H*(l*ii*(bk-y)+r*hh*(y-ak))
    return ex(r,th,ti),ex(c,Jh,Ji)
   sT,sA=read(s,hs,[ak,bk],[hh,ii]);dgs=list(map(K,range(-8,-1)))
   def obs(y):T,A=read(y,h(y),[ak,bk,s],[hh,ii,hs]);return sT*A-sA*T
   PP=sum((obs(y)*prod([(Z-z)/(y-z) for z in dgs if z!=y],start=Q([1])) for y in dgs),Q([]));assert PP(K(61))==obs(K(61));assert (U3.degree(),PP.degree(),U3.gcd(PP).degree())==(3,6,0);piv=deter([rows[i][:4] for i in js]);z=piv*U3[3]*fres(U3,PP);assert not z.is_zero();witness=witness*int(z.norm())%p;cut[U3.degree(),PP.degree(),U3.gcd(PP).degree()]+=n1
  # Certify the complete triple gcd in u, not the first pair alone.
  g1=T0.gcd(F0);cc=fres(T0//g1,F0//g1)*fres(g1//q,F1//q);assert not cc.is_zero();witness=witness*int(cc.norm())%p;assert witness;ledger.append((ft,witness))
 assert sum(cut.values())==(16 if rear else 42);sf=P//P.gcd(P.derivative());assert sf.degree()==(19 if rear else 56);print('terminal-Gauss true fourth, dual gap, and actual fifth elimination',p,v,front,rear,ig,sorted(counts.items()),sorted(cut.items()),flush=True);return sf/sf.leading_coefficient(),ledger
