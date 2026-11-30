"""Independent rear-cubic interpolation and opposite, gap-first, elimination."""
from flint import nmod_mpoly_ctx,nmod_poly
from itertools import combinations
from math import prod
def hor(cs,z):
 y=0*z
 for c in list(cs)[::-1]:y=y*z+c
 return y
def pilot(p,v,front,rear,slot,ig=0):
 L=[1,-20,90,-140,70];M=[-1,12,-30,20];G=nmod_poly(L,p);nodes=sorted(int(z) for z,e in G.roots());assert len(nodes)==4;xi=nodes[ig];C=nmod_mpoly_ctx.get(('u','s'),p);u,s=C.gens();one=C.constant(1);zero=one-1;iv=lambda n:pow(n%p,-1,p);A=(2+2*v)%p;B=(2-2*v if front else 3+4*v)%p;m=(0 if front else (1+6*v)*iv(2))%p;ha=(A-1)*iv(2)%p;hb=(B-1-m)*iv(2)%p;ze,aa,hh,ha0=(A,B,ha,hb) if slot==0 else (B,A,hb,ha);g=xi*iv(ze)%p;x=(1-g)%p;gp=lambda z:hor(L,g*z);mp=lambda z:hor(M,g*z);MS=hh*iv(mp(ze))%p;bas=(ha0-MS*mp(aa))*iv(gp(aa))%p
 def hs(z):return -(z**3*iv(3)-z*z-(A+B)*(z*z*iv(2)-z)+A*B*(z-1))*iv((-4*iv(3)+2*(A+B)-2*A*B)%p)
 def div(z,a):q,r=divmod(z,a);assert not r;return q
 Den=div(gp(s),s-ze);Num=div(hs(s)-MS*mp(s)-bas*gp(s),(s-aa)*(s-ze));hraw=lambda X:(MS*hor(M,X)+bas*hor(L,X))*Den+(X*iv(g)-aa)*hor(L,X)*Num
 k=1+2*u-u*u;H=-2+u+4*u*u-u**3;J=2+3*u-12*u*u+4*u**3;c=x-g*u;d=x-g*(2-u) if rear else x-2*g*u;hx,hc,hd=map(hraw,(x,c,d));T=div((2-u)*hc-u*hd+2*(u-1)*k*hx,u*(u-1)*(u-2)) if rear else div(H*hd+2*J*hc-k*J*hx,u*u)
 LP=G//nmod_poly([-xi,1],p);little=lambda z:hor(list(map(int,LP.coeffs())),z);r8=k if rear else -k*J;s8=one if rear else H
 def Vn(y):return k*r8*(c-d)*little(x)*(y-c)*(y-d)-r8*(x-d)*little(c)*(y-x)*(y-d)+k*s8*(x-c)*little(d)*(y-x)*(y-c)
 def make(alt):
  Z=[g*aa,g*s];HC=[ha0,hs(s)];ta=[h*(y-x)*(y-c)*(y-d) for h,y in zip(HC,Z)];rr=[]
  for h,y in zip(HC,Z):
   if alt:tot=Den*h*Vn(y)-r8*(x-d)*(c-d)*little(y)*((y-c)*k*hx+(x-y)*hc)
   else:tot=Den*h*Vn(y)+(x-c)*(x-d)*little(y)*((d-y)*r8*hc+(y-c)*k*s8*hd)
   rr.append(tot)
  return ta[0]*rr[1]-ta[1]*rr[0]
 sites=[g*aa,g*s,x,c,d];F=make(False);F2=make(True)
 assert T and F and F2
 # This is only a modular diagnostic; every removed physical factor must be paid in the original field.
 guards={'u':u,'k':k,'H':H if not rear else one,'J':J if not rear else one,'Den':Den,'Num':Num,'sA':s-A,'sB':s-B,'xi-x':one*(xi-x),'xi-c':xi-c,'xi-d':xi-d}
 for i,a in enumerate(sites):
  for j,b0 in enumerate(sites[:i]):guards[str(i)+'-'+str(j)]=one*(a-b0)
 def clean(f):
  for z in guards.values():
   if z:
    while (gg:=f.gcd(z)).total_degree()>0:f=f//gg
  return f
 F=clean(F);F2=clean(F2);R=T.resultant(F,1);dc=R.to_dict();P=nmod_poly([int(dc.get((i,0),0)) for i in range(R.degrees()[0]+1)],p);return locals()

from flint import fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx
from collections import Counter
from itertools import product
def solve(M):
 M=[r[:] for r in M];n=len(M)
 for i in range(n):
  j=next((j for j in range(i,n) if not M[j][i].is_zero()),None)
  if j is None:return None
  M[i],M[j]=M[j],M[i];d=M[i][i];M[i]=[a/d for a in M[i]]
  for j in range(n):
   if j!=i:c=M[j][i];M[j]=[a-c*b for a,b in zip(M[j],M[i])]
 return [r[-1] for r in M]
def walk(p,v,fr,re,sl,ig):
 D=pilot(p,v,fr,re,sl,ig);P=D['P'];g,A,B,m,xi,hA,hB,a=map(lambda k:D[k],('g','A','B','m','xi','ha','hb','aa'));cnt=Counter()
 def pack(f):
  ds=f.to_dict();return [nmod_poly([int(ds.get((i,j),0)) for i in range(f.degrees()[0]+1)],p) for j in range(f.degrees()[1]+1)]
 T,F,E=map(lambda k:pack(D[k]),('T','F','F2'))
 for ft,mu in P.factor()[1]:
  n=ft.degree();K0=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,ft.coeffs()))));Q0=fq_default_poly_ctx(K0);u=K0.gen() if n>1 else K0(-int(ft[0]));pol=lambda G:Q0([K0(list(map(int,(f%ft).coeffs()))) for f in G]);gs=pol(T).gcd(pol(F)).gcd(pol(E));uk=1+2*u-u*u
  if not gs.degree()>=1:cnt['no common fourth']+=n;continue
  if u.is_zero() or uk.is_zero() or (re and (u==1 or u==2)):cnt['forbidden tail']+=n;continue
  for sf,ms in gs.factor()[1]:
   ds=sf.degree()
   if ds==1:K,Q=K0,Q0;u0=u;s=-sf[0]/sf[1]
   else:
    K=fq_default_ctx(p,n*ds,var='z');Q=fq_default_poly_ctx(K);us=Q(list(map(int,ft.coeffs()))).roots();assert len(us)==n;u0=us[-1][0];cv=lambda z:hor(list(map(int,z.to_list())),u0);sr=Q([cv(z) for z in sf.coeffs()]).roots();assert len(sr)==ds;s=sr[-1][0]
   gg,aa,bb,mm,ha,hb,ix,act=map(K,(g,A,B,m,hA,hB,xi,a));x=1-gg;c=x-gg*u0;d=x-gg*(2-u0 if re else 2*u0);k=1+2*u0-u0*u0;H=-2+u0+4*u0*u0-u0**3;J=2+3*u0-12*u0*u0+4*u0**3;Z=Q.gen();la=Q([1,-20,90,-140,70]);l3=Q([-1,12,-30,20]);zero=K(0);one=K(1);sites=[ix,gg*act,gg*s,x,c,d];W=n*ds
   if any(z==t for j,z in enumerate(sites) for t in sites[:j]):cnt['physical gap']+=W;continue
   def H4(y):return -(y**3/3-y*y-(aa+bb)*(y*y/2-y)+aa*bb*(y-1))/(-4*one/3+2*(aa+bb)-2*aa*bb)
   def coeff(y):return [l3(gg*y),la(gg*y),y*la(gg*y)]
   sh=solve([coeff(z)+[h] for z,h in zip([aa,bb,s],[ha,hb,H4(s)])])
   if sh is None or sh[2].is_zero():cnt['lower/exceptional shape']+=W;continue
   shape=tuple(sh);hv=lambda y:sum((x*w for x,w in zip(shape,[hor(l3.coeffs(),gg*y),hor(la.coeffs(),gg*y),y*hor(la.coeffs(),gg*y)])),0*y);hhx,hc,hd=map(lambda z:hv(z/gg),(x,c,d));r8=k if re else -k*J;s8=one if re else H;rho=lambda y:((d-y)*r8*hc+(y-c)*k*s8*hd)/(k*r8*(d-c));lp=la//(Z-ix);tail=[x,c,d];weights=[lp(x),lp(c)/k,lp(d)*s8/r8];V=Q([])
   for j,t in enumerate(tail):V+=weights[j]*prod([(Z-z)/(t-z) for i,z in enumerate(tail) if i!=j],start=Q([1]))
   G3=prod([Z-z for z in tail],start=Q([1]));ls=[]
   for y in (act,s):
    yp=gg*y;h=hv(y);ls.append([h*V(yp)-lp(yp)*rho(yp),-h*G3(yp)])
   nz=next((j for j,(t,h) in enumerate(ls) if not t.is_zero()),None)
   if nz is None:cnt['lambda pivot loss']+=W;continue
   lam=ls[nz][1]/ls[nz][0];assert all(a*lam==b for a,b in ls);Q3=G3+lam*V;D8=hv(Z/gg)*Q3-lam*lp*rho(Z);G5=prod([Z-z for z in sites[1:]],start=Q([1]));U,rr=divmod(D8,G5);assert rr.is_zero() and U.degree()==3;U=hor(U.coeffs(),gg*Z);sh=H4(s)
   def taum(y,h,cp,hp):
    n0=len(cp);M=[y-1-2*h,y*y/2-y-2*h,y**3/3-y*y-4*h/3];ts=[]
    if n0==2:al=(cp[1]*M[0]-M[1])/(cp[1]-cp[0]);ts=[al,M[0]-al]
    else:
     for j,z in enumerate(cp):
      t,v=[a for i,a in enumerate(cp) if i!=j];ts.append((M[2]-(t+v)*M[1]+t*v*M[0])/((z-t)*(z-v)))
    return [h,y*h,y**3-y**4/4+2*h+sum((a*b**3 for a,b in zip(ts,cp)),0*y),h+sum((a*b for a,b in zip(ts,hp)),0*y)]
   def det(M):
    if len(M)==1:return M[0][0]
    return sum(((-1)**i*w*det([r[:i]+r[i+1:] for r in M[1:]]) for i,w in enumerate(M[0])),M[0][0]*0)
   front=[[ha,aa*ha,aa**3-aa**4/4+2*ha,ha],[hb,bb*hb,bb**3-bb**4/4+2*hb+mm*aa**3,hb+mm*ha],taum(s,sh,[aa,bb],[ha,hb])];Y=taum(Z,hv(Z),[aa,bb,s],[ha,hb,sh]);E5=det([[Q([z]) for z in r] for r in front]+[Y]);cnt['actual fifth',U.degree(),E5.degree(),U.gcd(E5).degree()]+=W
 assert cnt==Counter({('actual fifth',3,6,0):(16 if re else 42),'no common fourth':(2 if re else 6)});print('independent gap-first polynomial, rear cubic fitted at three true pegs, literal fifth',p,v,fr,re,sl,ig,P.degree(),sorted((str(k),z) for k,z in cnt.items()),flush=True)
if __name__=='__main__':
 for p,vs in ((20297,(1992,18305)),(20887,(8241,12646))):
  for v in vs:
   for fr,re,sl,ig in product((True,False),(True,False),range(2),range(4)):walk(p,v,fr,re,sl,ig)
