"""No common-root assumption at the actual lost star fifth. Only original undifferentiated signed cofactor."""
from pathlib import Path
import sys,itertools
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'sdirk-eight-silent-one-eight-reverse-live-quadratic-T-regular-fifth-slope-closed'))
from star_slope_loss import raw_loss
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'sdirk-eight-mixed-quintic-two-ordinary-holes-weight-independent-eighth'))
from common import FP,FC,MP,check,field,extend,assemble,TR,nmod_poly

def line(P,xs,ys):
 X=P.gen();out=P(0);b=P(1)
 for x,y in zip(xs,ys):out+=b*((y-out(x))/b(x));b*=X-x
 return out

def cross(a,b):return [a[j]*b[k]-a[k]*b[j] for j,k in ((1,2),(2,0),(0,1))]
def dot(a,b):return sum((i*j for i,j in zip(a,b)),a[0]*0)
def d5(K,mat):
 a=[m[:] for m in mat];d=K(1)
 for j in range(len(a)):
  i=next((i for i in range(j,len(a)) if not a[i][j].is_zero()),None)
  if i is None:return K(0)
  if j!=i:a[j],a[i]=a[i],a[j];d=-d
  k=a[j][j];d*=k
  for i in range(j+1,len(a)):
   q=a[i][j]/k
   for c in range(j+1,len(a)):a[i][c]-=q*a[j][c]
 return d

def ctrl(p,v,u,alternate=False):
 check(p,v,u);G,ns,ds,*_=raw_loss();n,r=divmod(G,ds);assert not r and G.degree()==16 and n.degree()==12 and n.gcd(ds).degree()==0
 md=lambda z:nmod_poly([int(c.p)*pow(int(c.q),-1,p)%p for c in z.coeffs()],p);N,S,D=map(md,(n,ns,ds));assert N.degree()==12 and N.gcd(D).degree()==0;records=[]
 for f,e in N.factor()[1]:
  assert e==1;K,P,g=field(f,p);xx=P.gen();ev=lambda f:P(list(map(int,f.coeffs())))(g);s=ev(S)/ev(D);yn=(3*s-1)/2;A=K(2+2*v);B=K(2-2*v);ha=(A-1)/2;hb=(B-1)/2;hs=(6-18*s+9*s*s-s**3)/8;a,b,q,y=g*A,g*B,g*s,g*yn;x=1-g;c=x-g*u;k=K(1+2*u-u*u);sites=[a,b,q,c,x];ell=xx**4-2*xx**3+9*xx*xx/7-2*xx/7+K(1)/70;C=xx**3-3*xx*xx/2+3*xx/5-K(1)/20;cols=[xx*ell,-ell,C];bases=[line(P,sites[:3],[q0(z)/h for z,h in zip(sites,(ha,hb,hs))]) for q0 in cols];w=[]
  for z in sites:
   d=K(1)
   for j in sites:
    if j!=z:d*=z-j
   w.append(ell(z)/d)
  assert all(z!=j for z,j in itertools.combinations([*sites,y],2)) and not (ev(D)*g*hs*k).is_zero();J=[]
  for j,z in zip(cols,bases):
   h0=z(x)-xx*j(x);h1=k*z(c)-2*xx*j(c);h2=sum((i*z(e0)/h for i,e0,h in zip(w,sites,(ha,hb,hs))),K(0))+xx*(2*w[3]*z(c)/k+w[4]*z(x));J.append((h0,h1,h2))
  rows=list(zip(*J));n0=dot(cross(*rows[:2]),rows[2]);assert n0.degree()==3;unit=int((n0[3]*ev(D)*g*hs*k).norm())*int(N.leading_coefficient())%p;ans=[]
  for rr,m in n0.factor()[1]:
   F,R,ip,r=extend(K,P,rr);c0=R.gen();lift=lambda z:R([ip(k) for k in z.coeffs()]);mat=[[lift(z)(r) for z in row] for row in rows];poss=[cross(i,j) for i,j in itertools.combinations(mat,2)];sh=next((b for b in poss if not all(z.is_zero() for z in b)),None)
   assert sh is not None and m==1
   su=sum((q*lift(z) for q,z in zip(sh,cols)),R(0));ta=sum((q*lift(z) for q,z in zip(sh,bases)),R(0));L=lift(ell);points=[ip(d) for d in (*sites,y)];mm=[[su(z)*z**i for i in range(4)]+[ta(z)**2*L(z)] for z in points]
   if alternate:
    pp=R(1);xr=R.gen()
    for e0 in points:pp*=xr-e0
    def io(q,j):return sum((z/(i+j+1) for i,z in enumerate(q.coeffs())),F(0))
    mm=[]
    for xi in points:
     wi,r0=divmod(pp,xr-xi);assert r0.is_zero();mm.append([su(xi)*io(wi,j) for j in (2,1,0)]+[-ta(xi)**2])
   cs=[d5(F,list(q0)) for q0 in itertools.combinations(mm,4 if alternate else 5)];j=next((v for v in cs if not v.is_zero()),None);assert j is not None,(p,v,u,f.degree(),rr.degree(),alternate);ans.append((rr.degree(),m,'ordinary cardinal unit' if alternate else 'nodal unit'))
   l0=next(z for z in sh if not z.is_zero());unit=unit*int((j*l0).norm())%p
  print('fixed both-slope-loss heights without any common-root hypothesis',p,v,u,f.degree(),ans,flush=True);records.append((f,unit))
 return N/N.leading_coefficient(),records
if __name__=='__main__':
 for p,v,u in ((1031,279,316),(1783,79,191),(65521,181,34073)):
  for vv in (v,-v):ctrl(p,vv,u)
