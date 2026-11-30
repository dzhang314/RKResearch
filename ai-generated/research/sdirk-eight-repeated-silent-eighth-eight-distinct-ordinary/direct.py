"""Independent Hilbert-kernel fit, scalar terminal interpolation and five-row, division-free cofactor minors."""
from source import HERE,source,mod,nmod,basecheck,lit
from flint import fq_default_ctx,fq_default_poly_ctx
from fractions import Fraction as Q
from functools import lru_cache
@lru_cache(None)
def hilbert():
 M=[[Q(1,1+i+j) for j in range(4)]+[Q(i==j) for j in range(4)] for i in range(4)]
 for i in range(4):
  d=M[i][i];M[i]=[q/d for q in M[i]]
  for j in range(4):
   if j!=i:
    d=M[j][i];M[j]=[a-d*b for a,b in zip(M[j],M[i])]
 return [[int(q) if q.denominator==1 else None for q in row[4:]] for row in M]
def kernel(z,r):return sum(hilbert()[i][j]*z**i*r**j for i in range(4) for j in range(4))
def ph(K,v,fr):
 a=K(2+2*v);b=K(2-2*v if fr=='star' else 3+4*v);m=K(0) if fr=='star' else K(1+6*v)/2;return a,b,m,(a-1)/2,(b-1-m)/2
def rawH(z,h,A,B):
 a,b,c=lit.ord3(z,h);return c-(A+B)*b+A*B*a
def hf(z,A,B):
 j=rawH(z,0*z,A,B);return -j/(rawH(z,1+0*z,A,B)-j)
def dep(p,v,u,fr):
 basecheck(p,v,u);K=fq_default_ctx(p,1);W=fq_default_poly_ctx(K);X=W.gen();A,B,m,ha,hb=ph(K,v,fr);k=K(1+2*u-u*u);L=lambda z:lit.leg(z)[0]
 def gap(g,pure):
  a,b,c,x,r=g*A,g*B,1-g*(1+u),1-g,1-g*(1+2*u)
  S=L if pure else lambda z:kernel(z,r)
  T=lit.ips(X,[a,b],[S(a)/ha,S(b)/hb]);return (b-a)*(2*S(c)*T(x)-k*S(x)*T(c))
 h=[]
 for pure,deg in ((False,13),(True,9)):
  z=[K(j) for j in range(1,deg+2)];H=lit.ips(X,z,[gap(g,pure) for g in z]);assert H.degree()==deg and all(H(K(j))==gap(K(j),pure) for j in (19,31,43,97));h.append(H)
 full=source(fr);assert all(nmod(f,p)==mod(o,p,v,u) for f,o in zip(h,full))
 r=1-X*(1+2*u);assert h[1].gcd(L(r)).degree()==0 and h[0].gcd(L(r)).degree()==0
 n=0
 for fi,ef in lit.factors(h[0]):
  assert ef==1;F,P,ip,g=lit.extend(K,W,fi);Y=P.gen();aa,bb,hA,hB=map(ip,(A,B,ha,hb));a,b,c,x,rv=g*aa,g*bb,1-g*(1+u),1-g,1-g*(1+2*u);pe=[a,b,c,x]
  assert not rawH(rv/g,F(0),aa,bb).is_zero();K0=lambda z:kernel(z,rv);T=lit.ips(Y,[a,b],[K0(a)/hA,K0(b)/hB])
  # From the actual two predecessor taps of fourth, reconstruct the entire proper quadratic and hold out three values.
  vs=[]
  for j in range(12):
   y=F(j)
   if y in (aa,bb):continue
   vs.append((y,(K0(g*y)-T(g*y)*hf(y,aa,bb))/((y-aa)*(y-bb))))
   if len(vs)==6:break
  j=lit.ips(Y,[z for z,t in vs[:3]],[t for z,t in vs[:3]]);assert j.degree()==2 and all(j(z)==t for z,t in vs[3:])
  for fy,ey in lit.factors(j):
   U,V,jp,y=lit.extend(F,P,fy);r0=jp(rv);ns=list(map(jp,pe))+[jp(g)*y];S=lambda z:kernel(z,r0);t=lit.cast(V,T,jp);M=[[S(z)*z**i for i in range(4)]+[(z-r0)*t(z)**2*L(z)] for z in ns];D=lit.det(U,M);assert not D.is_zero()
   n+=fi.degree()*fy.degree()*ey
 assert n==26;print('independent two complete terminal arrays, true fourth and five-peg raw cofactor ranks',fr,p,v,u,n,flush=True)
def run4(p,v,u,fr):
 K=fq_default_ctx(p,1);P=fq_default_poly_ctx(K);X=P.gen();A,B,m,ha,hb=ph(K,v,fr);k=K(1+2*u-u*u)
 H=rawH(X,P.zero(),A,B)
 assert H.degree()==3 and H.gcd(H.derivative()).degree()==0
 n=0;vals=[]
 for fi,e in lit.factors(H):
  U,W,ip,s=lit.extend(K,P,fi);X=W.gen();a,b,m0,hA,hB,uu,kk=map(ip,(A,B,m,ha,hb,K(u),k));assert not(s+1+2*uu).is_zero();g=1/(s+1+2*uu);r=g*s;c=1-g*(1+uu);t=1-g;lf=lambda z:lit.leg(g*z)[0];assert not lf(s).is_zero()
  L=lit.ips(X,[a,b],[lf(a)/hA,lf(b)/hB]);la=lit.ips(X,[a,b],[U(1),(hB+m0*hA)/hB]);lt=lit.ips(X,[a,b],[(a**3-a**4/4+2*hA)/hA,(b**3-b**4/4+2*hB+m0*a**3)/hB]);aa,tt=lit.literal(U,X,[a,b],[hA,hB],s,U(0));sa=aa/lf(s);st=tt/lf(s)
  def row(z,h):
   a0,t0=lit.literal(U,X,[a,b,s],[hA,hB,U(0)],z,h);return a0-la(z)*h-sa*(lf(z)-L(z)*h),t0-lt(z)*h-st*(lf(z)-L(z)*h)
  a0,t0=row(X,W.zero());ap,tp=row(X,W.one());ap-=a0;tp-=t0;J,rem=divmod(a0*tp-ap*t0,(X-a)*(X-b)*(X-s));assert rem.is_zero() and J.degree()==2
  for j,ej in lit.factors(J):
   F,E,jp,y=lit.extend(U,W,j);gv,rv,cv,tv,sv,k1,aa,bb,hh,jj=map(jp,(g,r,c,t,s,kk,a,b,hA,hB));Y=E.gen();ev=lambda f:lit.cast(E,f,jp)(y)
   c1,c2,l1,l2=map(ev,(a0,t0,ap,tp));assert not(l1.is_zero() and l2.is_zero());hf=-c1/l1 if not l1.is_zero() else -c2/l2;assert (c1+l1*hf).is_zero() and (c2+l2*hf).is_zero()
   l=lambda z:lit.leg(z)[0];q=lambda z:kernel(z,rv)
   lp=lit.ips(Y,[gv*aa,gv*bb],[l(gv*aa)/hh,l(gv*bb)/jj]);qp=lit.ips(Y,[gv*aa,gv*bb],[q(gv*aa)/hh,q(gv*bb)/jj]);ep=l(gv*y)-hf*lp(gv*y);eq=q(gv*y)-hf*qp(gv*y);S=lambda z:eq*l(z)-ep*q(z);T=lambda z:eq*lp(z)-ep*qp(z)
   d=2*S(cv)*T(tv)-k1*S(tv)*T(cv);assert not d.is_zero();n+=int(fi.degree()*j.degree()*ej)
   vals.append((fi.degree(),j.degree(),int(d.norm())))
 assert n==6;print('actual fourth coincides with eighth, complete fifths, projective last relation',p,v,u,fr,n,vals)
if __name__=='__main__':
 for p,v,u in ((5023,849,3020),(65521,181,34073)):
  for fr in ('star','arithmetic'):
   for t in (v,p-v):
    dep(p,t,u,fr);run4(p,t,u,fr)
