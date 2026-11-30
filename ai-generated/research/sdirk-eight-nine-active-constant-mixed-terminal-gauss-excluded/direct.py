"""A two-tail interpolating affine line, three-physical-front coefficient solve, and opposite elimination."""
from flint import nmod_mpoly_ctx,nmod_poly
from itertools import combinations,product
from math import prod
def hor(cs,z):
 v=0*z
 for c in list(cs)[::-1]:v=v*z+c
 return v
def pilot(p,v,fr,re,ig=0,second=False):
 ll=[1,-20,90,-140,70];mm=[-1,12,-30,20];G=nmod_poly(ll,p);xi=sorted(int(z) for z,e in G.roots())[ig];C=nmod_mpoly_ctx.get(('u','s'),p);u,s=C.gens();one=C.constant(1);z=one-1;iv=lambda x:pow(int(x)%p,-1,p);A=(2+2*v)%p;B=(2-2*v if fr else 3+4*v)%p;m=(0 if fr else (1+6*v)*iv(2))%p;ha=(A-1)*iv(2)%p;hb=(B-1-m)*iv(2)%p;g=(1-xi)%p;x=xi;L=lambda y:hor(ll,y);M=lambda y:hor(mm,y);b0a=ha*iv(L(g*A))%p;b0b=hb*iv(L(g*B))%p;b1a=M(g*A)*iv(L(g*A))%p;b1b=M(g*B)*iv(L(g*B))%p;bt0=(b0b-b0a)*iv(B-A)%p;bt1=(b1b-b1a)*iv(B-A)%p;b0=lambda y:b0a+(y-A)*bt0;b1=lambda y:b1a+(y-A)*bt1
 def hs(y):return -(y**3*iv(3)-y*y-(A+B)*(y*y*iv(2)-y)+A*B*(y-1))*iv(-4*iv(3)+2*(A+B)-2*A*B)
 def div(P,Q):a,r=divmod(P,Q);assert not r;return a
 Den=div(M(g*s)-b1(s)*L(g*s),(s-A)*(s-B));Num=div(hs(s)-b0(s)*L(g*s),(s-A)*(s-B));slope=bt0*Den-bt1*Num;raw=lambda X:b0(X*iv(g))*L(X)*Den+(M(X)-b1(X*iv(g))*L(X))*Num
 k=1+2*u-u*u;H=-2+u+4*u*u-u**3;J=2+3*u-12*u*u+4*u**3;c=x-g*u;d=x-g*(2-u if re else 2*u);hx,hc,hd=map(raw,(x,c,d));T=div((2-u)*hc-u*hd+2*(u-1)*k*hx,u*(u-1)*(u-2)) if re else div(H*hd+2*J*hc-k*J*hx,u*u)
 rr=k if re else -k*J;n8=one if re else H;lP=G//nmod_poly([-x,1],p);lp=lambda y:hor(list(map(int,lP.coeffs())),y)
 sites=[one*g*A,one*g*B,g*s,c,d];ss=[ha,hb,hs(s)]
 def get(second):
  out=[]
  for y,h0 in zip(sites[:3],ss):
   wn=lp(c)*rr*(d-y)+k*n8*lp(d)*(y-c);pn=(d-y)*rr*hc+(y-c)*k*n8*hd
   if second:bb=Den*h0*wn-lp(y)*pn
   else:bb=Den*h0*wn*(x-c)-lp(y)*rr*(d-c)*((y-c)*k*hx+(x-y)*hc)
   G0=(y-c)*(y-d);out.append([h0*G0,bb,-h0*G0*y])
  return sum((out[0][j]*(out[1][(j+1)%3]*out[2][(j+2)%3]-out[1][(j+2)%3]*out[2][(j+1)%3]) for j in range(3)),z)
 F=get(True);F2=get(False)
 guards={'u':u,'d-x':d-x,'d-c':d-c,'k':k,'H':one if re else H,'J':one if re else J,'den':Den,'num':Num,'slope':slope,'sA':s-A,'sB':s-B,'sx':g*s-x}
 for j,y in enumerate(sites):
  for i,t in enumerate(sites[:j]):guards[str(j)+'-'+str(i)]=one*(y-t)
 def clean(F):
  for z in guards.values():
   if z:
    while (d:=F.gcd(z)).total_degree()>0:F=F//d
  return F
 F,F2=clean(F),clean(F2);R=T.resultant(F,1);dic=R.to_dict();P=nmod_poly([int(dic.get((i,0),0)) for i in range(R.degrees()[0]+1)],p);return locals()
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
def walk(p,v,fr,re,ig):
 D=pilot(p,v,fr,re,ig);P=D['P'];g,A,B,m,xi,hA,hB=map(lambda k:D[k],('g','A','B','m','xi','ha','hb'));cnt=Counter()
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
   gg,aa,bb,mm,ha,hb,ix=map(K,(g,A,B,m,hA,hB,xi));x=1-gg;c=x-gg*u0;d=x-gg*(2-u0 if re else 2*u0);k=1+2*u0-u0*u0;H=-2+u0+4*u0*u0-u0**3;J=2+3*u0-12*u0*u0+4*u0**3;Z=Q.gen();la=Q([1,-20,90,-140,70]);l3=Q([-1,12,-30,20]);zero=K(0);one=K(1);sites=[ix,gg*aa,gg*bb,gg*s,c,d];W=n*ds
   if any(z==t for j,z in enumerate(sites) for t in sites[:j]):cnt['physical gap']+=W;continue
   def H4(y):return -(y**3/3-y*y-(aa+bb)*(y*y/2-y)+aa*bb*(y-1))/(-4*one/3+2*(aa+bb)-2*aa*bb)
   def coeff(y):return [l3(gg*y),la(gg*y),y*la(gg*y)]
   sh=solve([coeff(z)+[h] for z,h in zip([aa,bb,s],[ha,hb,H4(s)])])
   if sh is None or sh[2].is_zero():cnt['lower/exceptional shape']+=W;continue
   shape=tuple(sh);hv=lambda y:sum((x*w for x,w in zip(shape,[hor(l3.coeffs(),gg*y),hor(la.coeffs(),gg*y),y*hor(la.coeffs(),gg*y)])),0*y);hhx,hc,hd=map(lambda z:hv(z/gg),(x,c,d));r8=k if re else -k*J;s8=one if re else H;rho=lambda y:((d-y)*r8*hc+(y-c)*k*s8*hd)/(k*r8*(d-c));lp=la//(Z-ix);v0=lp(c)/k;v1=lp(d)*s8/r8;V=(v0*(d-Z)+v1*(Z-c))/(d-c);G2=(Z-c)*(Z-d);ls=[]
   for y in (aa,bb,s):
    yp=gg*y;h=hv(y);gv=h*G2(yp);ls.append([gv,h*V(yp)-lp(yp)*rho(yp),-gv*yp])
   sol=None
   for i in range(3):
    M0=[q for j,q in enumerate(ls) if j!=i];ans=solve(M0)
    if ans is None:continue
    sol=ans;break
   if sol is None:cnt['unknown residual pair']+=W;continue
   dpar,lam=sol;assert all(a*dpar+b*lam==t for a,b,t in ls);Q3=G2*(Z+dpar)+lam*V;D8=hv(Z/gg)*Q3-lam*lp*rho(Z);G5=prod([Z-z for z in sites[1:]],start=Q([1]));U,rr=divmod(D8,G5);assert rr.is_zero() and U.degree()==3;U=hor(U.coeffs(),gg*Z);sh=H4(s)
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
 assert cnt==Counter({('actual fifth',3,6,0):(16 if re else 42)})
 print('terminal independent gap-first / three front rows solve',p,v,fr,re,ig,P.degree(),sorted((str(k),z) for k,z in cnt.items()),flush=True)
if __name__=='__main__':
 for p,vs in ((20297,(1992,18305)),(20887,(8241,12646))):
  for v in vs:
   for fr,re,ig in product((True,False),(True,False),range(4)):walk(p,v,fr,re,ig)
