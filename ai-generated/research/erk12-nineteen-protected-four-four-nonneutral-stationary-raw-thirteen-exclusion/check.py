"""Six original adjoint constraints on the entire squarefree quartic algebra (characteristic zero)."""
from pathlib import Path
import sys
from itertools import permutations
from math import prod
sys.path.insert(0,str(Path(__file__).resolve().parents[1] /
        'erk12-nineteen-protected-four-four-nonneutral-stationary-raw-thirteen-spectrum'))
from spectrum import K, P0, T, ONE, ev, spectrum

class Q:
 def __init__(self,v):
  if isinstance(v,Q):self.v=v.v
  else:self.v=red(coerce(v))
 def __add__(s,t):return Q(s.v+Q(t).v)
 __radd__=__add__
 def __neg__(s):return Q(-s.v)
 def __sub__(s,t):return s+-Q(t)
 def __rsub__(s,t):return -s+Q(t)
 def __mul__(s,t):return Q(s.v*Q(t).v)
 __rmul__=__mul__
 def __pow__(s,n):return prod([s]*n,start=Q(1))
 def __truediv__(s,t):return Q(s.v*inv(Q(t).v))
 def __rtruediv__(s,t):return Q(t)/s
 def __bool__(s):return bool(s.v)
 def __eq__(s,t):return s.v==Q(t).v
def solve(la,ea):
 global red,inv,coerce
 A,p,E,m,q,D,N,g=spectrum(la,ea)
 coerce=P0
 red=lambda x:x.div(g)[1]
 def inv(x):
  a,b=g,x;v,w=P0(0),ONE
  while b:
   u,r=a.div(b);a,b=b,r;v,w=w,v-u*w
  assert a.degree()==0,"division requires a unit on the whole quartic"
  return red(v/a.c[0])
 u=Q(T);z=u*Q(N)/Q(D);pk=lambda X:ev([Q(c) for c in p],X);qk=lambda X:ev([Q(c) for c in q],X)
 x=-Q(p[2])+pk(u)*Q(q[2])/qk(u)-u-z
 A=Q(A);E=Q(E);m=list(map(Q,m))
 alpha=-u**2/(2*pk(u));beta=-u**3/(3*pk(u))
 d1=lambda x:x**2/2+alpha*pk(x)
 d2=lambda x:x**3/3+beta*pk(x)
 ys=[x,z,u];pp=list(map(pk,ys))
 w=[(m[2]-(ys[(i+1)%3]+ys[(i+2)%3])*m[1]+ys[(i+1)%3]*ys[(i+2)%3]*m[0])/((ys[i]-ys[(i+1)%3])*(ys[i]-ys[(i+2)%3])) for i in range(3)]
 assert all(sum(W*y**k for W,y in zip(w,ys))==m[k] for k in range(5))
 assert pk(z)*u**3 == z**2*(3*u-2*z)*pk(u)
 edges=[[Q(0)]*3 for i in range(3)]
 edges[2][1]=d1(z)/u
 edges[1][0]=(u*d1(x)-d2(x))/(z*(u-z))
 edges[2][0]=(d2(x)-z*d1(x))/(u*(u-z))
 edgesA=[((A-y)*w[l]-sum(edges[l][k]*w[k] for k in range(l)))/E for l,y in enumerate(ys)]
 adv=lambda vs,k:sum(ys[l]**k*vs[l] for l in range(3))
 assert adv(edgesA,1)==A**2/2 and adv(edgesA,2)==A**3/3
 def read(vs,clock):
  return (sum(pp[l]*vs[l] for l in range(3)), adv(vs,3)-clock**4/4)
 rs=[read([edges[l][k] for l in range(3)],y) for k,y in enumerate(ys)]
 OA,VA=read(edgesA,A);lag=[prod([(A-z)/(y-z) for j,z in enumerate(ys) if j!=k],start=Q(1)) for k,y in enumerate(ys)]
 UA=sum(lag[k]*(y-A)/pp[k]*rs[k][0] for k,y in enumerate(ys))
 PA=sum(lag[k]*(y-A)/pp[k]*rs[k][1] for k,y in enumerate(ys))
 gate=OA*PA-VA*UA
 assert not gate, 'the first two residue equations must be mutually consistent'
 # Low->high polynomial functions in a new scalar e with coefficients in Q.
 def add(s,t):
  a=[(s[i] if i<len(s) else Q(0))+(t[i] if i<len(t) else Q(0)) for i in range(max(len(s),len(t)))]
  while a and not a[-1]:a.pop()
  return a
 def mul(s,t):
  a=[]
  for i,c in enumerate(s):a=add(a,[Q(0)]*i+[c*v for v in t])
  return a
 def scale(s,t):return [v*t for v in s]
 def sub(s,t):return add(s,scale(t,-1))
 def polydiv(s,t):
  a=[];s=s[:]
  while len(s)>=len(t):
   k=len(s)-len(t);q=s[-1]/t[-1]
   a=add(a,[Q(0)]*k+[q]);s=sub(s,[Q(0)]*k+scale(t,q))
  return a,s
 def pgcd(s,t):
  while t:s,t=t,polydiv(s,t)[1]
  return scale(s,1/s[-1]) if s else s
 def interp(xs,vs):
  s=[]
  for i,(y,v) in enumerate(zip(xs,vs)):
   f=[v]
   for j,t in enumerate(xs):
    if j!=i:f=scale(mul(f,[-t,Q(1)]),1/(y-t))
   s=add(s,f)
  return s
 if g.gcd(UA.v).degree()==0:ka=OA/UA
 else:ka=VA/PA
 assert ka*UA==OA and ka*PA==VA and ka
 polys=[interp(ys,[(y-A)/pp[k]*rs[k][j] for k,y in enumerate(ys)]) for j in (0,1)]
 def readhigh(vs,clock):
  return (sum(pp[l]*ys[l]*vs[l] for l in range(3)),adv(vs,4)-clock**5/5)
 wrows=[readhigh([edges[l][k] for l in range(3)],y) for k,y in enumerate(ys)]
 wa=readhigh(edgesA,A)
 polys.extend(interp(ys+[A],[(y-A)/pp[k]*wrows[k][j] for k,y in enumerate(ys)]+[wa[j]/ka]) for j in (0,1))
 pp1=[Q(i) for i in p];Y=[Q(0),Q(1)];yma=[-A,Q(1)];Ypow=lambda n:[Q(0)]*n+[Q(1)]
 RHS=[mul(yma,add(scale(Ypow(2),Q(1)/2),scale(pp1,alpha))),mul(yma,add(scale(Ypow(3),Q(1)/3),scale(pp1,beta))),mul(pp1,polys[0]),add(mul(yma,scale(Ypow(4),Q(1)/4)),mul(pp1,polys[1])),mul(pp1,polys[2]),add(mul(yma,scale(Ypow(5),Q(1)/5)),mul(pp1,polys[3]))]
 sites=ys+[A]
 cols=[[h,h**2,pk(h) if j<3 else Q(0),h**3,h*pk(h) if j<3 else Q(0),h**4] for j,h in enumerate(sites)]
 # Pick exact pivots when defined.
 for k in range(4):
  i=next(i for i in range(k,6) if g.gcd(cols[k][i].v).degree()==0)
  for c in cols:c[k],c[i]=c[i],c[k]
  RHS[k],RHS[i]=RHS[i],RHS[k]
  ix=1/cols[k][k]
  for i in range(k+1,6):
   d=cols[k][i]*ix
   for c in cols:c[i]=c[i]-d*c[k]
   RHS[i]=sub(RHS[i],scale(RHS[k],d))
 assert len(RHS[4])==len(RHS[5])==7
 G=pgcd(RHS[4],RHS[5])
 common=len(G)-1
 for yy in sites:
  while G and not ev(G,yy):
   G,rem=polydiv(G,[-yy,Q(1)]);assert not rem
 assert G==[Q(1)]
 print(f'PASS {la} {ea}: degree-4 algebra, unit pivots, two sextics, gcd degree {common}, no new clock.',flush=True)


if __name__=='__main__':
 for la,ea in permutations(range(5),2):
  solve(la,ea)
 print('PASS all twenty orientations in characteristic zero: the raw-13/failure-14 chronology is excluded.')
