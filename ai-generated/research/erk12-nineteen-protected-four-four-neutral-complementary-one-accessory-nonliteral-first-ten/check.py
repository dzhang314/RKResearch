"""One remaining exterior-suffix cut, over an explicitly finite algebra."""
import sys
from pathlib import Path
base=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(base/'erk12-nineteen-protected-four-four-neutral-complementary-paired-complete'))
from certificate import K,roots,monic,J,ev,orbits,sp,rem,T,M,ZERO,ONE,lead,DT,det,norm,P0,tout
from flint import nmod_mpoly_ctx
from functools import reduce
from math import prod
def dk(ar):
 if len(ar)==1:return ar[0][0]
 return sum((-1)**i*c*dk([row[:i]+row[i+1:] for row in ar[1:]]) for i,c in enumerate(ar[0]))
def run(pi):
 a,*xx=[roots[k] for k in pi];s=[1-j for j in xx];nd=[K(0),*roots,K(1)];f=monic(nd[:-1]);G=lambda u:J(f,u)
 def cardinal(k):
  l=monic(q for q in nd[:-1] if q!=k);return [(J(l,i)-G(i)*J(l,a)/G(a))/ev(l,k) for i in xx]
 N=[cardinal(k) for k in xx];kk=cardinal(a) # N is adjoint
 m=[[sp(N[j][i])-(T+M*sp(s[j]) if i==j else ZERO) for i in range(4)] for j in range(4)]
 D=det(m);D=rem(D*sp(1/lead(D)[1]));assert DT(D)[-1]==ONE
 ext=[sp(v) for v in kk];tab=m+[ext];ns=[norm(D,det([r for j,r in enumerate(tab) if j!=k])) for k in range(4)]
 g=reduce(lambda u,v:u.gcd(v),ns)
 assert g.degree()==6 and g.c[-1]==K(1) and [p.degree() for p in ns]==[9]*4
 return s,N,m,D,g
def raw_check(s,N,m,D,g,verbose=False,p=479,w=44):
 assert (131769*w**8-1197900*w**6+3314190*w**4-2689500*w*w+30625)%p==0
 def val(n):
  return sum(int(t.numer())*pow(int(t.denom()),-1,p)*pow(w,j,p) for j,t in enumerate(n.w))%p
 c=nmod_mpoly_ctx.get(('a','b'),p);a,b=c.gens()
 def red(poly):
  ret={}
  for (i,j,k),t in poly.terms():ret[i,j]=(ret.get((i,j),0)+int(t.numer())*pow(int(t.denom()),-1,p)*pow(w,k,p))%p
  return c.from_dict(ret)
 di=red(D);gg=c.from_dict({(0,j):val(q) for j,q in enumerate(g.c)})
 assert gg.degrees()==(0,6) and gg.leading_coefficient()==1 and di.degrees()[0]==4 and di.leading_coefficient()==1
 tab=[[red(q) for q in row] for row in m]; const=lambda x:c.constant(x)
 rd=lambda x:(x%di)%gg
 mul=lambda a,b:rd(a*b)
 h=[rd((-1)**i*dk([r[:i]+r[i+1:] for r in tab[:3]])) for i in range(4)]
 den=[reduce(mul,[h[j] for j in range(4) if i!=j]) for i in range(4)]
 F=[monic(s[j] for j in range(4) if j!=i) for i in range(4)] # prod(z-s_j), harmless sign
 eq=[]
 for l in range(3): # top cubic cancels by the eigen-equations
  r=[mul(den[j],sum((mul(h[i],const(val(N[j][i]*F[i][l]))) for i in range(4)),const(0))) for j in range(4)]
  eq.append([rd((r[k]-r[0])*val(s[1]-s[0])-(r[1]-r[0])*val(s[k]-s[0])) for k in (2,3)])
 x,y=zip(*eq)
 def pair(i,j):return rd(x[i]*y[j]-x[j]*y[i])
 a=pair(0,2);R=rd(a*a-pair(0,1)*pair(1,2))
 def normres(R):
  inner=di.resultant(R,'a'); full=gg.resultant(inner,'b');assert full.total_degree()<=0
  return int(full(0,0))
 assert all(normres(f) for f in h)
 out=normres(R);assert out;return out
from polynomial import degdrop
def honest(s,N):
 for j0 in range(4):
  k=[row[j0] for row in N];assert all(k)
  def equations(h):
   z=[h[j]*sum((N[j][i]*k[i]*prod((h[t] for t in range(4) if t!=i),start=P0(1))
       for i in range(4)),P0(0))/k[j] for j in range(4)]
   return [(z[r]-z[0])*(s[1]-s[0])-(z[1]-z[0])*(s[r]-s[0]) for r in (2,3)]
  f,g=equations([P0(1)]*4);assert f or g
  f,g=equations([P0(x)-P0([0,1]) for x in s])
  assert degdrop(f.gcd(g),[P0([-x,1]) for x in s]).degree()==0
if __name__=='__main__':
 for pi in orbits():
  s,N,m,D,g=run(pi);honest(s,N)
  print('PASS',''.join(map(str,pi)),'4 honest-column gcds; shift degrees 9,9,9,9 -> 6; resultant norm mod 479',raw_check(s,N,m,D,g))
