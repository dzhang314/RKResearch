from flint import nmod_mpoly_ctx,nmod_poly,fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx
from itertools import product
from collections import Counter
def hor(cs,z):
 y=z*0
 for c in list(cs)[::-1]:y=y*z+c
 return y
def solve(rows):
 rows=[a[:] for a in rows];n=len(rows)
 for j in range(n):
  k=next(k for k in range(j,n) if not rows[k][j].is_zero());rows[k],rows[j]=rows[j],rows[k];a=rows[j][j];rows[j]=[z/a for z in rows[j]]
  for k in range(n):
   if j!=k:a=rows[k][j];rows[k]=[x-a*y for x,y in zip(rows[k],rows[j])]
 return [r[-1] for r in rows]
def extend(F,Q,p,fac):
 d=fac.degree()
 if d==1:return F,Q,lambda z:z,-fac[0]/fac[1]
 K=fq_default_ctx(p,F.degree()*d);R=fq_default_poly_ctx(K);fielddef=R(list(map(int,F.modulus().coeffs())));base=fielddef.roots()[0][0];inc=lambda z:hor(list(map(int,z.to_list())),base);rr=R([inc(z) for z in fac.coeffs()]).roots();assert len(rr)==d
 return K,R,inc,rr[0][0]
L=[1,-20,90,-140,70]
def direct(p,v,bet,front,rear):
 T=nmod_mpoly_ctx.get(('g','u'),p);g,u=T.gens();inv=lambda z:pow(z,-1,p);I=T.constant(1);P=nmod_poly(L,p);X=nmod_poly([0,1],p);cub,rm=divmod(P,X-bet);assert not rm;C=lambda z:hor(list(map(int,cub.coeffs())),z);xx=1-g;cc=xx-g*u;dd=xx-g*(2-u if rear else 2*u);k=1+2*u-u*u;H=-2+u+4*u*u-u**3;J=2+3*u-12*u*u+4*u**3
 def div(a,b):h,r=divmod(a,b);assert not r;return h
 a=div(C(cc)-k*C(xx),u)
 if rear:b=div(C(cc)-C(dd),cc-dd)
 else:b=div(H*C(dd)+2*J*C(cc)-k*J*C(xx),u*u)
 R=a.resultant(b,0);pg=nmod_poly([int(R.to_dict().get((0,i),0)) for i in range(R.degrees()[1]+1)],p);counts=Counter()
 for fq,n in pg.factor()[1]:
  du=fq.degree();F=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,fq.coeffs()))));Q=fq_default_poly_ctx(F);uu=F.gen() if du>1 else F(-int(fq[0]))
  if (uu*(1+2*uu-uu*uu)).is_zero() or (rear and (uu-1)*(uu-2)==0):continue
  zz=Q.gen();bi=lambda f:sum((int(r0)*zz**i*uu**j for (i,j),r0 in f.to_dict().items()),zz*0);G=bi(a).gcd(bi(b))
  for fg,ng in G.factor()[1]:
   K0,Q0,tr0,gg=extend(F,Q,p,fg);ug=tr0(uu)
   if gg.is_zero():continue
   x=1-gg;c=x-gg*ug;d=x-gg*(2-ug if rear else 2*ug);assert not ((c-x)*(d-x)*(d-c)*(x-bet)*(c-bet)*(d-bet)).is_zero()
   z=Q0.gen();A=K0((2+2*v)%p);B=K0((2-2*v if front else 3+4*v)%p);m=K0(0 if front else ((1+6*v)*inv(2))%p);h2=(A-1)/2;h3=(B-1-m)/2;cc0=Q0(list(map(int,cub.coeffs())));qA=cc0(gg*A);qB=cc0(gg*B);slope=(h3/qB-h2/qA)/(B-A);pr=(h2/qA+slope*(z-A))*hor(cc0.coeffs(),gg*z)
   def row4(Y,hy):return Y**3/3-Y*Y-4*hy/3-(A+B)*(Y*Y/2-Y-2*hy)+A*B*(Y-1-2*hy)
   y4=K0(bet)/gg;assert not row4(y4,K0(0)).is_zero();deg0=du*fg.degree();counts['4']+=deg0
   s4,rem=divmod(row4(z,pr),(z-A)*(z-B));assert rem.is_zero() and s4.degree()==2
   for fs,ns in s4.factor()[1]:
    K,R1,inc,s=extend(K0,Q0,p,fs);Z=R1.gen();ga,aa,bb,xa,ca,da,mt,hh,ii=map(inc,(gg,A,B,x,c,d,m,h2,h3));qp=R1([inc(q) for q in pr.coeffs()]);g6=R1.one()
    for h in (ga*aa,ga*bb,ga*s,xa,ca,da):g6*=Z-h
    L0=R1(L);C0=R1(list(map(int,cub.coeffs())));W=R1([sum(L0[j]/(j-i) for j in range(i+1,5)) for i in range(4)]);g0,invW,_=W.xgcd(C0);assert g0==1;V=((Z-bet)*invW)%C0
    cols=[(C0*Z**i)%g6 for i in range(5)]+[V%g6];rhs=(-C0*Z**5)%g6;ss=solve([[col[j] for col in cols]+[rhs[j]] for j in range(6)]);D8=C0*R1(ss[:5]+[K(1)])+V*ss[5];Q2,rem=divmod(D8,g6);assert rem.is_zero() and Q2.degree()==2;Q2=hor(Q2.coeffs(),ga*Z)
    ts=aa**3-aa**4/4+2*hh;tt=bb**3-bb**4/4+2*ii+mt*aa**3
    def read(y,h,sites,hs):
     moms=[y-1-2*h,y*y/2-y-2*h,y**3/3-y*y-4*h/3];www=solve([[q**j for q in sites]+[moms[j]] for j in range(len(sites))]);ta=y**3-y**4/4+2*h+sum((q**3*t for q,t in zip(sites,www)),K(0));ab=h+sum((t*q for t,q in zip(www,hs)),K(0))
     def rem0(z,zA,zB):return hh*ii*(bb-aa)*z-h*(ii*(bb-y)*zA+hh*(y-aa)*zB)
     return rem0(ta,ts,tt),rem0(ab,hh,ii+mt*hh)
    hs=qp(s);v4,w4=read(s,hs,[aa,bb],[hh,ii]);sites=[aa,bb,s];hh0=[hh,ii,hs]
    def lit(y,h):w,z=read(y,h,sites,hh0);return v4*z-w4*w
    assert not lit(K(bet)/ga,K(0)).is_zero();pts=[K(i) for i in (1,2,4,6,8,9)];P5=R1.zero()
    for y in pts:
     z=R1.one()
     for a0 in pts:
      if a0!=y:z=z*(Z-a0)/(y-a0)
     P5+=z*lit(y,qp(y))
    assert P5.degree()==5 and P5(K(17))==lit(K(17),qp(K(17)));P2,rem=divmod(P5,(Z-aa)*(Z-bb)*(Z-s));assert rem.is_zero() and P2.degree()==2 and P2.gcd(Q2)==1;counts['5 and 6/7']+=deg0*fs.degree()
 expected=6 if rear else 14;assert counts['4']==expected and counts['5 and 6/7']==2*expected;print('independent gap-first cubic and monic eight-site coefficient solve',p,v,bet,front,rear,sorted(counts.items()),flush=True)
def eighth(p,bet):
 P=nmod_poly([1,-20,90,-140,70],p);Z=nmod_poly([0,1],p);C=P//(Z-bet);J=nmod_poly([2,3,-12,4],p);den=1+2*Z;k=1+2*Z-Z*Z
 def eval3(n):return sum((int(C[j])*n**j*den**(3-j) for j in range(4)),Z*0)
 assert J.gcd(eval3(bet+(1+bet)*Z)-k*eval3(bet+2*Z)).degree()==0
if __name__=='__main__':
 for p in (15233,15289):
  vs=[v for v in range(p) if 2*v*v%p==1];br=[int(z) for z,_ in nmod_poly(L,p).roots()]
  for bb in br:eighth(p,bb)
  for v,zz,f,r in product(vs,br,(True,False),(True,False)):direct(p,v,zz,f,r)
