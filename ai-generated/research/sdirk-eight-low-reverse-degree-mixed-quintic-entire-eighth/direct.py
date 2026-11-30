"""Independent exact ghost-shape reconstruction by six scalar fits in the two original number fields."""
from pathlib import Path
from flint import fmpq_poly as P
from hashlib import sha256
import json
ROOT=Path(__file__).resolve().parent
def digest(f):return sha256(json.dumps([[int(a.p),int(a.q)] for a in f.coeffs()],separators=(',',':')).encode()).hexdigest()
# Each F is a polynomial in X with coefficients rational polynomials in t modulo the original h.
class FX:
 def __init__(self,x):
  if isinstance(x,FX):x=x.a
  if not isinstance(x,list):x=[x]
  self.a=[(w if isinstance(w,P) else P([w]))%self.H for w in x]
  while self.a and self.a[-1].is_zero():self.a.pop()
 def __add__(s,b):
  b=FX(b);return FX([s[i]+b[i] for i in range(max(len(s.a),len(b.a)))])
 def __mul__(s,b):
  b=FX(b);v=[P([]) for _ in range(max(0,len(s.a)+len(b.a)-1))]
  for i,x in enumerate(s.a):
   for j,y in enumerate(b.a):v[i+j]+=x*y
  return FX(v)
 def __getitem__(s,i):return s.a[i] if i<len(s.a) else P([])
 def __neg__(s):return FX([-v for v in s.a])
 def __sub__(s,b):return s+-FX(b)
 def __rsub__(s,b):return FX(b)+-s
 __rmul__=__mul__;__radd__=__add__
 def __pow__(s,n):
  result=FX(1)
  for i in range(n):result*=s
  return result
 def at(s,x):
  v=P([])
  for w in reversed(s.a):v=(v*x+w)%s.H
  return v
 def of(s,x):
  v=FX(0)
  for w in reversed(s.a):v=v*x+w
  return v
 def __divmod__(s,b):
  b=FX(b);assert b.a;iv=inv(b.a[-1]);q=FX(0);s=FX(s)
  while len(s.a)>=len(b.a):
   u=FX([0]*(len(s.a)-len(b.a))+[(s.a[-1]*iv)%s.H]);q=q+u;s=s-u*b
  return q,s
 def __mod__(s,b):return divmod(s,b)[1]
 def exact(s,b):
  q,r=divmod(s,b);assert not r.a;return q
 def __truediv__(s,b):return s*inv(b if isinstance(b,P) else P([b]))
 def __eq__(s,b):return s.a==FX(b).a
def inv(a):
 g,x,y=a.xgcd(FX.H);assert g==1;return x%FX.H
def GCD(a,b):
 while b.a:a,b=b,a%b
 return a/a.a[-1]
def solve(fr,d):
 h=P(d['h']);FX.H=h;X=FX([0,1]);t=P([0,1]);U=FX(t+1);E=X**2-4*X+2;H=(6-18*X+9*X**2-X**3)/8
 L=X**4-2*U*X**3+9*U**2*X**2/7-2*U**3*X/7+U**4/70
 C=X**3-3*U*X**2/2+3*U**2*X/5-U**3/20
 l=2*(X-3)*L%E;w=2*(X-3)*C%E;D=(L-H*l).exact(E);B=(C-H*w).exact(E)
 # Unique normalized pure T=0 direction through the two star pegs. Explicitly solve P0*L+C=0 mod monic E.
 c0,c1=(C%E).a;l0,l1=(L%E).a;den=(l0*(l0+4*l1)+2*l1*l1)%h
 p0=FX([(-(l0+4*l1)*c0-2*l1*c1)*inv(den),(l1*c0-l0*c1)*inv(den)])
 S0=p0*L+C;V=S0.exact(E);beta=-(p0*l+w).exact(E);assert len(beta.a)<=1;nu0=beta[0];assert p0*l+w+E*nu0==0
 if fr=='cubic':
  # The genuine two interior cubic-head clocks are the roots of X²+zX+p, z=d1/d2.
  z=(D[1]*inv(D[2]))%h;assert len(V.a)==4
  s0=(z*z-V[2]*z*inv(V[3])+V[1]*inv(V[3]))%h;Q=FX([s0,z,1]);assert V%Q==0
  assert len((D%Q).a)==1 and GCD(E*H,Q)==1 and (z*z-4*s0)%h!=0
  dd=(D%Q)[0]
  def actual(v):
   p1=((H*v-B)%Q)/dd
   return p1*l+w+E*v,p1
  r0=nu0
 else:
  # Both marked clocks must annihilate V for the unique zero-T trial. Determine the single physical-clock cut without any T-pencil minors.
  s=GCD(V,V.of((3*X-1)/2));assert len(s.a)==2;s0=-s[0];y=(3*s0-1)/2;assert s0!=y
  ds=D.at(s0);ly=l.at(y);dy=D.at(y);hs=H.at(s0)
  F=(4*(5-s0)*ds/3+ly)%h;v=(D[2]*(s0+y)+D[1])%h;hy=(H.at(y)+v*E.at(y)*(y-s0)*inv(F))%h
  # Solve for (constant P, linear P, ν) by the two undivided physical readings and the independent equation P(y)=r.
  def actual(r):
   def row(i,hi):
    lu=(L.at(i)-l.at(i)*hi)%h;nv=(-E.at(i)*hi)%h;rhs=(w.at(i)*hi-C.at(i))%h
    return [lu,(lu*i)%h,nv,rhs]
   M=[row(s0,hs),row(y,hy),[P([1]),y,P([]),r]]
   for k in range(3):
    j=next(j for j in range(k,3) if not M[j][k].is_zero());M[k],M[j]=M[j],M[k];a=inv(M[k][k]);M[k]=[(z*a)%h for z in M[k]]
    for j in range(3):
     if j!=k:
      a=M[j][k];M[j]=[(z-a*t)%h for z,t in zip(M[j],M[k])]
   u=FX([M[0][-1],M[1][-1]]);nu=M[2][-1];return u*l+w+E*nu,u
  r0=p0.at(y)
 assert digest(s0)==d['siteDigest'] and digest(r0)==d['zeroDigest'];a,p=actual(r0);assert a==0 and p==p0
 a,_=actual(P([]));a1,_=actual(P([1]));b=a1-a;assert not b[2].is_zero()
 for i in range(3):
  r,s=P(d['a'+str(i)]),P(d['b'+str(i)])
  assert (a[i]*s-b[i]*r)%h==0
  for v in (P([0]),P([1]),P([2,1])):assert (r+s*v)%h==0 or (a[i]+b[i]*v)%h!=0
 assert all(((a[i]+b[i]*r0)%h).is_zero() for i in range(3))
 print('independent zero direction from two ordinary-peg reductions and two cubic roots; full source coordinate, affine pencil-zero and three row pairs matched',fr,h.degree(),digest(s0),digest(r0),flush=True)
if __name__=='__main__':
 d=json.loads((ROOT/'alignments.json').read_text())
 for k,v in sorted(d.items()):solve(k,v)
