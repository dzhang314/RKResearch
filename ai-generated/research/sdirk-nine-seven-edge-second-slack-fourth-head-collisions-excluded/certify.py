"""Exact unfixed-fifth moment identity followed by all complete marked collision-field images."""
from flint import fmpq_mpoly_ctx as CT,fmpq_mpoly,fmpq,fmpq_poly,nmod_poly as P
from pencil import rows,det,combinations
from math import factorial,prod
D8=[9088,33280,-890624,87808,10756480,-23126432,18823840,-6588344,823543]
def original():
 C=CT.get(('u','q','z','x'));u,q,z,x=C.gens();Q=sum(v*q**i for i,v in enumerate(D8));U=u*u-2*u-1;du=fmpq_poly(D8)
 def red(v):
  if not isinstance(v,fmpq_mpoly):v=C.constant(v)
  a,b,_,_=v.degrees()
  if a>1:v=v%U
  if b>7:v=v%Q
  return v
 def iv(v):
  h=[0]*8
  for (s,i,j,k),t in red(v).terms():assert s==j==k==0;h[i]=t
  g,v1,_=fmpq_poly(h).xgcd(du);assert g==1;return C.from_dict({(0,j,0,0):a for j,a in enumerate(v1)if a})
 a,b=rows(q,u,z,x,fmpq,red,iv,0);assert b['k0prime'].is_zero();Y,D=b['y'];assert Y.degrees()[2:]==D.degrees()[2:]==(1,0)
 c=lambda f,i:C.from_dict({(0,n,0,0):v for (s,n,j,k),v in f.terms()if j==i})
 h=red(c(Y,1)*c(D,0)-c(D,1)*c(Y,0));assert red(h*iv(h)).is_one();return C,(u,q,z,x),red,iv
def candidates(p,q,u,v):
 X=P([0,1],p);I=7*q%p;T=(I+2)%p;t,c,a=[j*q%p for j in (2,3,4)];iv=lambda t:pow(int(t)%p,-1,p)
 def n(f):
  g=f.integral();return g-int(g(-1))-f
 def mu(j,f):
  for k in range(j):f=n(f)
  g=f.integral();return int((g(T-1)-g(-1))/T)
 L3=n(n(n(X**0)));la=mu(7,X**0);N=lambda x:mu(3,(X-x)*(X-a)*L3);base=(X-u)*(X-v)*(X-t)
 for ty in range(5):
  def pair(h):return(h,[u,v,t,h][ty])if ty<4 else(a,h)
  def f(h):
   z,x=pair(h);U=base*(X-z)
   return(((c-x)*mu(3,(X-a)*U)if ty<4 else(c-a)*mu(3,(X-x)*U))*la-mu(4,U)*N(x))%p
  fc=[f(k)for k in range(4)];f2=(fc[2]+fc[0]-2*fc[1])*iv(2)%p;h=P([fc[0],fc[1]-fc[0]-f2,f2],p);assert h.degree()==(2 if ty==3 else 1)and h(3)==fc[3]
  rs=sorted(int(a)for a,n in h.roots()if n==1);assert len(rs)==h.degree()
  for rr in rs:
   z,x=pair(rr);hs=[u,v,t,z,c,x,a];assert len(set(hs))==6 and len(set(hs[:5]))==5 and x!=c!=a!=x and mu(4,base*(X-z))
   yield ty,z,x
def run(verbose=True):
 original();logs=[]
 for p,q in((191,138),(233,35)):
  dd=P(D8,p);assert dd.degree()==8 and not dd(q)and dd.derivative()(q);ss=sorted(int(a)for a,m in P([-1,-2,1],p).roots()if m==1);assert len(ss)==2
  iv=lambda x:pow(int(x)%p,-1,p);red=lambda x:x%p if isinstance(x,int)else x;pi=P([0,1],p);out=[]
  for u,v in (ss,ss[::-1]):
   rs=[];cc=[]
   for ty,z,x in candidates(p,q,u,v):
    a,b=rows(q,u,z,x,lambda a,b:a*iv(b)%p,red,iv,pi);Y,D=b['y'];assert b['k0prime']==0 and D;sig=Y*iv(D)%p
    healthy=[j for j in range(6)if j!=ty]if ty<4 else[0,1,2,4,6];cs=[det([a[j]for j in ix],red)for ix in combinations(healthy,4)];assert all(0<=f.degree()<=4 for f in cs)
    first=cs[0];assert first.degree()==4
    second=next(f for f in cs[1:]if first.gcd(f).degree()==0);d,s,t=first.xgcd(second);assert d==pi**0 and first*s+second*t==d
    unit=int(first.resultant(second));assert unit;rs.append((ty,z,x,sig,first.degree(),second.degree(),unit));cc.append([list(map(int,f))for f in(first,second,s,t)])
   assert len(rs)==6;out.append(rs)
   if u==ss[0]:logs.append((p,cc))
   if verbose:print('complete place',p,q,'donor',u,'healthy-row fifth-product (case,z,x,sum,degrees,unit)',rs)
 if verbose:print('original mu2(k)=0 and nonzero Mobius determinant; all twelve split head components plus both orientations use degree-preserving univariate vetoes')
 return logs
if __name__=='__main__':run()
