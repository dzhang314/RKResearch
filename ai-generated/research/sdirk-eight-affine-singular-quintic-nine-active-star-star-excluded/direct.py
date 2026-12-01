from original import models
from flint import nmod_poly,fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
from functools import reduce
from math import prod
def rank(rows):
 a=[q[:] for q in rows];k=0
 for j in range(len(a[0])):
  ij=next((i for i in range(k,len(a)) if not a[i][j].is_zero()),None)
  if ij is None:continue
  a[ij],a[k]=a[k],a[ij];h=a[k][j];a[k]=[z/h for z in a[k]]
  for i in range(len(a)):
   if i!=k:
    q=a[i][j];a[i]=[v-q*w for v,w in zip(a[i],a[k])]
  k+=1
 return k
def case(F,P,g,lab,A,B):
 X=P.gen();a,b=(A-1)/2,(B-1)/2;L=P([1,-20,90,-140,70]);x=1-g;c=x-g*(1+X);d=x-g*(1-X);k=2-X*X
 raw=(1-X)*L(c)-(1+X)*L(d)+2*X*k*L(x);phi,rem=divmod(raw,X*(1-X*X));assert rem.is_zero() and phi.degree()==2 and phi[1].is_zero() and not phi[2].is_zero()
 vv=-phi[0]/phi[2];z=x-g;rear=(X-z)**2-g*g*vv;k=2-vv
 assert not k.is_zero() and not (vv*(vv-1)).is_zero()
 T=(L%rear)/k;assert T.degree()==1 and T(x)==L(x)
 la,lb=L(g*A),L(g*B);assert not (la*lb).is_zero();A0=a*T(g*A)/la;B0=b*T(g*B)/lb;M=(A0*(B-X)+B0*(X-A))/(B-A);assert M.degree()==1
 hc=-(X**3/3-X**2-(A+B)*(X**2/2-X)+A*B*(X-1))/(-4*F(1)/3+2*(A+B)-2*A*B)
 early=(X-A)*(X-B);Q,rem=divmod(M*L(g*X)-hc*T(g*X),early);assert rem.is_zero() and Q.degree()==3;Q=Q.monic()
 ell=(L(g*A)/a*(B-X)+L(g*B)/b*(X-A))/(B-A)
 D,rem=divmod(L(g*X)-ell*hc,early);assert rem.is_zero()
 if lab=='cubic':
  assert D.degree()==2
  total=-D[1]/D[2];both=Q.gcd(Q(total-X));assert both.degree()==2
  e=both(g**(-1)*X)*g*g;assert e.is_monic()
  add=1
 else:
  def red(f):return f%Q
  def inv(f):
   h,u,v=f.xgcd(Q);assert h==1;return u%Q
  s=X;y=(3*s-1)/2;hs=hc%Q;hy=red(M(y)*L(g*y)*inv(T(g*y)))
  def moments(y,h):return red(y-1-2*h),red(y*y/2-y-2*h),red(y**3/3-y*y-4*h/3)
  def calc(y,h,sites,amp):
   m0,m1,m2=moments(y,h);ls=[]
   for i,v in enumerate(sites):
    rest=[q for j,q in enumerate(sites) if j!=i]
    if len(rest)==1:
     rm=rest[0];ls.append(red((m1-rm*m0)*inv(v-rm)))
    else:
     q,t=rest;ls.append(red((m2-(q+t)*m1+q*t*m0)*inv((v-q)*(v-t))))
   return [red(L(g*y)),red(y**3-y**4/4+2*h+sum((l*n**3 for l,n in zip(ls,sites)),P(0))),red(h+sum((l*n for l,n in zip(ls,amp)),P(0)))]
  Z=lambda w:P([w]);sa,sb=Z(A),Z(B);ha,hb=Z(a),Z(b);v4=calc(s,hs,[sa,sb],[ha,hb]);v5=calc(y,hy,[sa,sb,s],[ha,hb,hs])
  va=[L(g*A),A**3-A**4/4+2*a,a];vb=[L(g*B),B**3-B**4/4+2*b,b]
  def resid(y,h,v):
   return [red(a*b*(B-A)*vv-h*(b*(B-y)*pp+a*(y-A)*qq)) for pp,qq,vv in zip(va,vb,v)]
  v4=resid(s,hs,v4);v5=resid(y,hy,v5)
  common=Q
  for i,j in ((0,1),(0,2),(1,2)):common=common.gcd(v4[i]*v5[j]-v4[j]*v5[i])
  assert common.degree()==1
  s=-common[0]/common[1];y=(3*s-1)/2;e=(X-g*s)*(X-g*y);add=1
 earlyphys=(X-g*A)*(X-g*B);G=earlyphys*e*(X-x)*rear;assert G.degree()==7 and G.is_monic() and G.gcd(L)==1
 W=P([sum((L[j]/(j-i) for j in range(i+1,5)),F(0)) for i in range(4)])
 h,iw,_=W.xgcd(L);assert h==1
 V=-((T*T*iw)%L);cols=[(X**j*L)%G for j in range(6)]+[V%G]
 assert rank([[q[i] for q in cols] for i in range(7)])==7
 return add
def run(p,lab,f):
 red=lambda c:int(c.p)*pow(int(c.q),-1,p)%p
 f0=nmod_poly([red(c) for c in f.coeffs()],p);assert f0.degree()==f.degree();A=nmod_poly([2,-4,1],p).roots();assert len(A)==2
 cnt=0
 for f1,e in f0.factor()[1]:
  assert e==1;K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,f1.coeffs()))));P=fq_default_poly_ctx(K);g=K.gen()
  for al,_ in A:cnt+=f1.degree()*case(K,P,g,lab,K(int(al)),K(4-int(al)))
 assert cnt==2*f.degree();print('direct original rear projection, literal fifth ranks, 7x7 physical system',lab,p,cnt,flush=True)
if __name__=='__main__':
 import sys
 for lab,raw,f,z in models():
  for p in list(map(int,sys.argv[1:])) or [20353,28921]:run(p,lab,f)
