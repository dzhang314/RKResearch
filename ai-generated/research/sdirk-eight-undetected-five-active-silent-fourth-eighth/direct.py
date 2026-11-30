"""Literal sample grids reconstruct both projected surfaces; each actual sixth tested as a scalar tap sum."""
from finite import *
from functools import lru_cache
import sys
import importlib.util
old=Path(__file__).resolve().parent.parent/'sdirk-eight-undetected-five-active-silent-fifth-eighth/direct.py';spmod=importlib.util.spec_from_file_location('direct_lit_five',old);L=importlib.util.module_from_spec(spmod);spmod.loader.exec_module(L)
def phase(K,v,fr):
 A=K(2+2*v);B=K(2-2*v if fr=='star' else 3+4*v);m=K(0) if fr=='star' else K(1+6*v)/2
 return A,B,m,(A-1)/2,(B-1-m)/2
def actual(K,g,s,y,v,fr):
 A,B,m,ha,hb=phase(K,v,fr);W=fq_default_poly_ctx(K);X=W.gen()
 def h4(x):
  def residual(h):
   a,b,c=L.ord3(x,h);return c-(A+B)*b+A*B*a
  v0=residual(K(0));return -v0/(residual(K(1))-v0)
 H=h4(s);lc=lambda z:L.leg(g*z)[0];ell=L.ips(X,[A,B],[lc(A)/ha,lc(B)/hb]);la=L.ips(X,[A,B],[K(1),(hb+m*ha)/hb]);lt=L.ips(X,[A,B],[(A**3-A**4/4+2*ha)/ha,(B**3-B**4/4+2*hb+m*A**3)/hb]);E=(s-A)*(s-B)
 av,tv=L.literal(K,X,[A,B],[ha,hb],s,H);d=(lc(s)-ell(s)*H)/E;ra=(av-la(s)*H)/E;rt=(tv-lt(s)*H)/E
 fa,ft=L.literal(K,X,[A,B,s],[ha,hb,H],y,K(0));a=ra*lc(y)-d*fa;t=rt*lc(y)-d*ft;c=rt*fa-ra*ft
 return (c,a,t,d,H,ra,rt),[A,B,s,y],[ha,hb,H,K(0)]
def at6(K,g,s,y,v,fr,src):
 (c,a,t,d,H,ra,rt),nd,hs=actual(K,g,s,y,v,fr);assert (a,t)==src
 if not (a.is_zero() and t.is_zero()):return (a if not a.is_zero() else t),'prior'
 global GAP
 regular=all(nd[i]!=nd[j] for i in range(4) for j in range(i)) and not d.is_zero()
 W=fq_default_poly_ctx(K);X=W.gen();t0=1-g;c0=t0-g*GAP;pe=[g*y,c0,t0];leg=[L.leg(z) for z in pe];co=[]
 for i,j in ((0,1),(0,2),(1,2)):
  a,b,c=leg[i];f,e,h=leg[j];D=a*e-b*f
  if not D.is_zero():co=[(b*h-c*e)/D,(f*c-a*h)/D];break
 assert co;l,c,p=L.leg(X);N=L.prod(W.one(),[X-a for a in pe]);N2,rr=divmod(p+co[0]*l+co[1]*c,N);assert rr.is_zero() and N2.degree()==2
 if '--split-quadratic' not in sys.argv:
  # Work with both physical choices of the missing ordinary clock without flattening a larger extension.
  xx=W.gen();z=xx/g;T=(z**4/4-z**3)%N2;la=L.leg(xx)[0]%N2;mom=[v%N2 for v in L.ord3(z,W.zero())]
  if regular:
   mom.append((T+(rt/d)*la)%N2);ts=[]
   for i,ei in enumerate(nd):
    card=L.prod(W.one(),[(xx-ek)/(ei-ek) for j,ek in enumerate(nd) if i!=j])
    ts.append(sum((card[k]*mom[k] for k in range(4)),W.zero())%N2)
   assert all((sum((tap*ei**k for tap,ei in zip(ts,nd)),W.zero())-mom[k])%N2==W.zero() for k in range(4))
   res=sum((tap*hi for tap,hi in zip(ts,hs)),W.zero())-(ra/d)*la
  else:
   vv=[d*j for j in mom]+[d*T+rt*la,ra*la];cols=[[ei**k for ei in nd] for k in range(4)]+[hs]
   res=sum(((-1)**i*L.det(K,cols[:i]+cols[i+1:])*vv[i] for i in range(5)),W.zero())
  assert res.gcd(N2).degree()==0
  return K(1),'sixth'
 # Independent optional absolute-field replay: actually split the missing quadratic and test every root separately.
 for z,ex in factors(N2):
  U,V,ip,w=extend(K,W,z);gg=ip(g);u=w/gg;ns=[ip(i) for i in nd];hh=[ip(i) for i in hs];la=L.leg(w)[0];mom=L.ord3(u,U(0));xx=V.gen();ts=[]
  if not regular:
   # An actual fifth may approach an earlier clock at a supplementary place. No divided tap fit survives that limit.
   DD=ip(d);vv=[DD*z for z in mom]+[DD*(u**4/4-u**3)+ip(rt)*la,ip(ra)*la];M=[[v**j for v in ns]+[vv[j]] for j in range(4)]+[hh+[vv[4]]];assert not L.det(U,M).is_zero();continue
  mom+=[u**4/4-u**3+ip(rt/d)*la]
  for i,a in enumerate(ns):
   pp=L.prod(V.one(),[(xx-k)/(a-k) for j,k in enumerate(ns) if i!=j]);ts.append(sum((pp[k]*mom[k] for k in range(4)),U(0)))
  assert all(sum((t*e**k for t,e in zip(ts,ns)),U(0))==mom[k] for k in range(4))
  assert not (sum((t*h for t,h in zip(ts,hh)),U(0))-ip(ra/d)*la).is_zero()
 return K(1),'sixth'
def fit(p,slots,rows):
 C=nmod_mpoly_ctx.get(('g','s','y'),p);xs=C.gens();B=[]
 for j,grid in enumerate(slots):
  b=[]
  for i,a in enumerate(grid):
   s=C.constant(1)
   for h,x in enumerate(grid):
    if i!=h:s*=(xs[j]-x)*pow((a-x)%p,-1,p)
   b.append(s)
  B.append(b)
 out=[C.constant(0) for _ in range(len(rows[0]))]
 for ix,vs in zip(itertools.product(*[range(len(z)) for z in slots]),rows):
  w=B[0][ix[0]]*B[1][ix[1]]*B[2][ix[2]]
  for j,c in enumerate(vs):out[j]+=int(c)*w
 return out
def sample(p,v,u,fr):
 K=fq_default_ctx(p,1);W=fq_default_poly_ctx(K);A,B,m,ha,hb=phase(K,v,fr);gds=[list(range(5)),[j for j in range(1,15) if K(j) not in (A,B)][:4],list(range(5))];prim=charts(fr,p,v,u);C=prim[0].context()
 rows=[actual(K,K(g),K(s),K(y),v,fr)[0][:3] for g,s,y in itertools.product(*gds)];c,f,t=fit(p,gds,rows);assert (c,f,t)==prim[:3]
 for g,s,y in ((19,31,23),(43,97,17),(0,15,41)):
  vv=actual(K,K(g),K(s),K(y),v,fr)[0][:3]
  for q,w in zip((c,f,t),vv):assert val(q,W,K(g),K(s),K(y))[0]==w
 # Orthogonal monic quintic evaluated at the three genuine ordinary pegs. The entire cubic-in-y/degree-nine-in-g ceiling is interpolated.
 def quad(g,y):
  pe=[g*y,1-g-g*u,1-g];M=[list(L.leg(z)) for z in pe];V=L.prod(K(1),[pe[i]-pe[j] for i in range(3) for j in range(i+1,3)]);return L.det(K,M)/V
 gds=[[j for j in range(2,20) if all(K(j*y) not in (1-K(j),1-K(j)*(1+u)) for y in range(1,5))][:10],[0],list(range(1,5))]
 r0,=fit(p,gds,[[quad(K(g),K(y))] for g,s,y in itertools.product(*gds)]);ref=prim[3];key=next(iter(r0.to_dict()));scale=(int(ref.to_dict()[key])*pow(int(r0.to_dict()[key]),-1,p))%p;n=r0*scale;assert n==ref
 for g,y in ((23,29),(41,39),(53,17)):assert val(n,W,K(g),W.zero(),K(y))[0]==K(scale)*quad(K(g),K(y))
 h=prim[11];x,s,y=C.gens()
 if fr=='arithmetic':
  hr=un(h,2);H0=h*pow(int(hr.leading_coefficient()),-1,p);aa,rem=divmod(c.resultant(f,1),H0**2);bb,rr=divmod(c.resultant(t,1),H0**2);assert rem.is_zero() and rr.is_zero() and (aa,bb)==prim[-2:]
 else:
  # Directly fit the noncubic specialization in y; some trial y may make the prescribed s equal a head, so choose different grid pegs.
  sy=[j for j in range(2,25) if K(2*j+1)/3 not in (A,B)][:7];gs=[list(range(5)),[0],sy]
  aa,=fit(p,gs,[[actual(K,K(g),K(2*y+1)/3,K(y),v,fr)[0][1]] for g,s,y in itertools.product(*gs)]);bb=aa;assert aa==prim[-2]
 print('independent complete literal (g,s,y) arrays, monic-quintic determinant interpolation, and projected parents',fr,p,v,u,flush=True)
 return (c,f,t,n,*prim[4:-2],aa,bb)
if __name__=='__main__':
 for p,v,u in ((5023,849,3020),(65521,181,34073)):
  GAP=u
  for fr in ('star','arithmetic'):
   for vt in (v,p-v):
    cs=sample(p,vt,u,fr)
    for ph in ('cubic','noncubic'):run(fr,p,vt,u,ph,cs,at6)
