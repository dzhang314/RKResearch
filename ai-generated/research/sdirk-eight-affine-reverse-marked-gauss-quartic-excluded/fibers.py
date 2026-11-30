"""Full original-degree sections for genuine affine T, pure quartic S sharing the affine root."""
from flint import nmod_poly,fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
from itertools import product,permutations
from math import prod
from collections import Counter
from pathlib import Path
import json
RP=Path(__file__).resolve().parent.parent/'sdirk-eight-clean-front-universal-fifth-clock/polynomials.json'
def ev(c,x):
 a=x*0
 for z in list(c)[::-1]:a=a*x+z
 return a
def det3(a):
 r=a[0][0]*0
 for k in range(3):r+=a[0][k]*(a[1][(k+1)%3]*a[2][(k+2)%3]-a[1][(k+2)%3]*a[2][(k+1)%3])
 return r
def walk(p,v,be,fr,ga):
 f0=nmod_poly([1,-20,90,-140,70],p);X=nmod_poly([0,1],p);C3,r=divmod(f0,X-be);assert not r;A,B=(2+2*v)%p,(2-2*v if fr else 3+4*v)%p;m=(0 if fr else (1+6*v)*pow(2,-1,p))%p;a,b=(A-1)*pow(2,-1,p)%p,(B-1-m)*pow(2,-1,p)%p;ds=json.loads(RP.read_text())['Star' if fr else 'Arith'];G=b*ev(C3.coeffs(),A*X)-a*ev(C3.coeffs(),B*X);msg=Counter();rows=[];assert G.degree()==3
 for gf,n in G.factor()[1]:
  witness=1; assert n==1; dg=gf.degree();F=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,gf.coeffs()))));U=fq_default_poly_ctx(F);g=F.gen() if dg>1 else F(-int(gf[0]));Z=U.gen();one=F(1);zero=F(0);x=1-g;tA,tB,aa,bb=map(F,(A,B,a,b));ch=lambda t:ev(list(map(int,C3.coeffs())),t)
  assert not g.is_zero() and not ch(g*tA).is_zero();sc=ch(g*tA)/aa;h=lambda t:ch(t)/sc
  M=-4*one/3+2*(tA+tB)-2*tA*tB;hc=-(Z**3/3-Z**2-(tA+tB)*(Z**2/2-Z)+tA*tB*(Z-1))/M
  sp=F(be)/g
  assert not hc(sp).is_zero();msg['marked fourth impossible']+=dg
  assert h(g*tA)==aa and h(g*tB)==bb
  s4,rr=divmod(h(g*Z)-hc,(Z-tA)*(Z-tB));assert rr.is_zero() and s4.degree()==1
  s=-s4[0]/s4[1]
  def fifth(g,s,Z,fld):
   ans=Z*0
   for i,j,k,t,n,d in ds:ans+=fld(n)/d*(v if t else 1)*g**j*s**k*Z**i
   return ans
  PP=fifth(g,s,Z,F);assert PP.degree()==2 and PP(sp).is_zero()
  hS=hc(s);m0=s-1-2*hS;m1=s*s/2-s-2*hS;ta=(tB*m0-m1)/(tB-tA);tb=m0-ta
  lit=lambda Y,h,tx,tt,th:[h,Y*h,Y**3-Y**4/4+2*h+sum((a*b**3 for a,b in zip(tt,tx)),zero),h+sum((a*b for a,b in zip(tt,th)),zero)]
  front=[lit(tA,aa,[],[],[]),lit(tB,bb,[tA],[F(m)],[aa]),lit(s,hS,[tA,tB],[ta,tb],[aa,bb])]
  U0,U1,U2=sp-1,sp*sp/2-sp,sp**3/3-sp*sp;marks=[tA,tB,s];zp=[]
  for j,z0 in enumerate(marks):
   c0,d0=[x for i,x in enumerate(marks) if i!=j];zp.append((U2-(c0+d0)*U1+c0*d0*U0)/((z0-c0)*(z0-d0)))
  rr=lit(sp,zero,marks,zp,[aa,bb,hS]);MM=front+[rr];D4=sum(((-1)**sum(pi[i]>pi[j] for i in range(4) for j in range(i+1,4))*prod((r[pi[k]] for k,r in enumerate(MM)),start=one) for pi in permutations(range(4))),zero);assert not D4.is_zero();msg['marked fifth impossible, true amplitude required']+=dg
  uu=(x-F(be))/(2*g);jmark=2+3*uu-12*uu**2+4*uu**3
  assert not jmark.is_zero();msg['marked eighth impossible']+=dg
  c=x-g*Z; ds0=x-g*(2-Z); k=1+2*Z-Z**2;Ts=(2-Z)*h(c)-Z*h(ds0)+2*(Z-1)*k*h(x)
  Ts,r=divmod(Ts,Z*(Z-1)*(Z-2));assert r.is_zero() and Ts.degree()==0;msg['star rear impossible']+=dg
  d=x-2*g*Z;H=-2+Z+4*Z**2-Z**3;J=2+3*Z-12*Z**2+4*Z**3;Ta=(H*h(d)+2*J*h(c)-k*J*h(x));Ta,r=divmod(Ta,Z**2);assert r.is_zero();assert Ta.degree()==3 and Ta.gcd(Ta.derivative()).degree()==0;msg['arithmetic gap grade',Ta.degree()]+=dg
  guards=[g,g*tA-be,g*tB-be,sc,s4[1],s-tA,s-tB,hc(sp),D4,jmark,Ts[0],Ta[3],PP[2]]; witness=int(prod(guards,start=one).norm())%p;assert witness
  for uf,nu in Ta.factor()[1]:
   ud=uf.degree();fd=dg*ud
   if fd==dg:K=F; Q=U;cv=lambda x:x
   else:
    K=fq_default_ctx(p,fd,var='z');Q=fq_default_poly_ctx(K);g1=Q(list(map(int,gf.coeffs()))).roots()[0][0];cv=lambda z:ev(list(map(int,z.to_list())),g1)
   ur=Q([cv(c) for c in uf.coeffs()]).roots();assert len(ur)==ud
   gg,ss,ax,bx,xx,SC=map(cv,(g,s,g*tA,g*tB,x,sc));z=Q.gen();PP1=Q([cv(co) for co in PP.coeffs()]);v0=K(0);v1=K(1)
   for u,mu in ur:
    cc=xx-gg*u;dd=xx-2*gg*u;kk=1+2*u-u*u;hc1=lambda z:ch(z)/SC;stat=[]
    for xi in [K(j) for j in ga if j!=be]:
     L=Q([1,-20,90,-140,70]);W=sum((L[j]/(j-i)*xi**i for i in range(4) for j in range(i+1,5)),v0);rho=(xi-cc)*kk*hc1(xx)+(xx-xi)*hc1(cc);V=prod((xi-mm for mm in (ax,bx,gg*ss,xx,cc,dd)),start=v1)*W*(xi-gg*z);stat.append([V,Q([rho*(xi-be)]),xi*V])
    P0=det3(stat);ww=PP1.gcd(P0).degree();assert ww==0;msg['true fifth coprime to nodal fifth',ww]+=dg
    a2,a1,a0=PP1[2],PP1[1],PP1[0];b2,b1,b0=P0[2],P0[1],P0[0]
    rr=(a2*b0-a0*b2)**2-(a2*b1-a1*b2)*(a1*b0-a0*b1);assert not rr.is_zero();witness=witness*int(rr.norm())%p
  assert witness;rows.append((gf,witness))
 print('full cubic diagonal and arithmetic rear fibers',p,v,be,fr,sorted(msg.items(),key=lambda z:str(z[0])),flush=True);return G/G.leading_coefficient(),rows
if __name__=='__main__':
 for p in (30119,30137):
  vv=[j for j in range(p) if 2*j*j%p==1];gg=[int(x) for x,n in nmod_poly([1,-20,90,-140,70],p).roots()]
  for v,be,fr in product(vv,gg,(True,False)):walk(p,v,be,fr,gg)
