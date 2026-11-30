"""Independent tap solver for a finite diagonal and actual symmetric rear product. No universal fifth receipt."""
from itertools import product
from math import prod
from collections import Counter
from flint import nmod_poly,fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
def hor(cs,t):
 z=t*0
 for c in cs[::-1]:z=z*t+c
 return z
def det(M):
 if len(M)==1:return M[0][0]
 return sum(((-1)**j*z*det([r[:j]+r[j+1:] for r in M[1:]]) for j,z in enumerate(M[0])),M[0][0]*0)
def solve(M,r):
 d=det(M);assert not d.is_zero();return [det([[r[k] if j==i else x for j,x in enumerate(row)] for k,row in enumerate(M)])/d for i in range(len(M))]
def check(p,v,be,fr,ga,gf,F,g,tail,contact,others,ratio):
 # tail=(first elementary sum, second elementary sum) of physical 8,9.
 dg=gf.degree();U=fq_default_poly_ctx(F);Z=U.gen();one=F(1);A=2+2*F(v);B=2-2*F(v) if fr else 3+4*F(v);m=F(0) if fr else (1+6*F(v))/2;hA=(A-1)/2;hB=(B-1-m)/2;L=[1,-20,90,-140,70];ell=lambda t:hor(L,t)
 q0=ell(g*A)/hA;q1=(ell(g*B)/hB-q0)/(g*(B-A));qh=lambda t:q0+q1*(t-g*A)
 inv=solve([[one,one,one],[one,A,B],[2*one/3,A*A,B*B]],[Z-1,Z**2/2-Z,Z**3/3-Z*Z]);first,a4,b4=inv;S,br=divmod(qh(g*Z)*first/2-ell(g*Z),(Z-A)*(Z-B));assert br.is_zero() and S.degree()==2
 if not contact:assert not first(F(be)/g).is_zero()
 x=1-g; tL=ell(x)/(qh(x)*(x-be));out=Counter()
 for sf,nu in S.factor()[1]:
  sd=sf.degree()
  if sd==1:K=F;V=U;lift=lambda v:v
  else:
   K=fq_default_ctx(p,sd*dg,var='w');V=fq_default_poly_ctx(K);gs=V(list(map(int,gf.coeffs()))).roots()[-1][0];lift=lambda z:hor(list(map(int,z.to_list())),gs)
  zs=V([lift(v) for v in sf.coeffs()]).roots();Y=V.gen();o=K(1);z0=K(0);gs,ca,cb,xc,A0,B0,aa,bb,m0,QL,QS,ts,tp,nonmark,rt,tl=map(lift,(g,g*A,g*B,x,A,B,hA,hB,m,q0,q1,tail[0],tail[1],others,ratio,tL));qq=lambda y:QL+QS*(y-ca)
  for s,_ in zs:
   sc=gs*s;hs=ell(sc)/qq(sc);M0=s-1-2*hs;M1=s*s/2-s-2*hs;sa=(B0*M0-M1)/(B0-A0);sb=M0-sa
   def line(y,h,ts,ws,rs):return [h,y*h,y**3-y**4/4+2*h+sum((w*t**3 for w,t in zip(ws,ts)),y*0),h+sum((w*t for w,t in zip(ws,rs)),y*0)]
   base=[line(A0,aa,[],[],[]),line(B0,bb,[A0],[m0],[aa]),line(s,hs,[A0,B0],[sa,sb],[aa,bb])];tags=(A0,B0,s);Mm=[[t**i for t in tags] for i in range(3)]
   def read(h):return det(base+[line(Y,h,tags,solve(Mm,[Y-1-2*h,Y*Y/2-Y-2*h,Y**3/3-Y*Y-4*h/3]),(aa,bb,hs))])
   e0=read(z0);E=qq(gs*Y)*e0+ell(gs*Y)*(read(o)-e0);assert E.degree()==5
   if not contact:assert not E(K(be)/gs).is_zero()
   mat=[];rhs=[];n=3 if contact else 2
   for bj in ga:
    if bj==be and not contact:continue
    z=K(bj);wl=sum((K(L[j])/(j-i)*z**i for i in range(4) for j in range(i+1,5)),z0);V1=(z-ca)*(z-cb)*(z-sc)*(z-xc)*wl
    if contact:
     V1*=z-nonmark;val=qq(z)*((sum(j*K(L[j])*z**(j-1) for j in range(1,5))/rt if bj==be else 0)-tl*qq(z))
    else:V1*=z*z-ts*z+tp;val=qq(z)**2
    mat.append([z**j*V1 for j in range(n)]+[-val]);rhs.append(-V1*z**n)
   co=solve(mat,rhs);N=V([co[j]*gs**j for j in range(n)]+[gs**n]);assert N.gcd(E).degree()==0;out['monic missing reconstruction vs full physical fifth',n]+=dg
 return out
