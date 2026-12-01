"""Independent projective stage-coordinate experiments, including a silent third stage and ordinary product controls."""
from itertools import permutations
from math import prod
from pathlib import Path
import json
def det(M,p):
 n=len(M);return sum((-1)**sum(t>s for i,t in enumerate(per) for s in per[i+1:])*prod(M[i][j] for i,j in enumerate(per)) for per in permutations(range(n)))%p
def run(p,u):
 inv=lambda a:pow(a%p,-1,p);half=inv(2);beta=(1+2*u-u*u)%p;kap=(4*u-beta*(2-u))%p;a=2*u*(3*u-2)*inv(kap)%p
 hs=[0,u,2*u];ds=[half,beta*half,(half+2*u-2*u*u+a*u)%p];ys=[0,0,a*u%p];front=[[],[u],[(2*u-a)%p,a]]
 def row(x):
  # Literal three physical equations in four homogeneous variables, not a normalized potential stage.
  E=[[-x,1,1,1],[0]+[2*t*t-v-x*t for t,v in zip(hs,ys)],[x*(half+x-half*x*x)]+[x*t-beta*d for t,d in zip(hs,ds)]]
  null=[(-1)**j*det([q[:j]+q[j+1:]for q in E],p)%p for j in range(4)]
  assert any(null) and all(sum(t*y for t,y in zip(q,null))%p==0 for q in E);return null
 ra={w:row(w) for w in range(p) if w not in [x%p for x in hs]};ext=[];tests=zero=posit=0
 den=u**8-8*u**7+21*u**6-6*u**5-41*u**4+4*u**3+26*u*u-2*u-4;num=u*(u-2)*(4*u*u+u-2)*(2*u**5-10*u**4+5*u**3+24*u**2-6*u-6)
 def evalpair(w,t):
  z=[1,1,1,ra[w][0],ra[t][0]];N=front+[ra[w][1:]+[0],ra[t][1:]+[0]];h=hs+[w,t];C=lambda v:[a*(b+1)%p for a,b in zip(v,h)];n=lambda v:[sum(a*b for a,b in zip(q,v))%p for q in N];A=lambda v:[(a+b)%p for a,b in zip(n(v),v)]
  def RR(v):return [(a-b-c)%p for a,b,c in zip(C(A(v)),A(C(v)),A(A(v)))]
  cc=C(z);c2=C(cc);D=[(a-half*b)%p for a,b in zip(A(cc),c2)];M=[RR(v) for v in [z,cc,c2,n(n(z))]];left=[(-1)**i*det([a[:i]+a[i+1:]for a in M],p)%p for i in range(5)];assert any(left)
  rw=lambda v:sum(a*b for a,b in zip(left,v))%p
  assert all(rw(v)==0 for v in M)
  return z,D,n,C,rw
 for w in sorted(ra):
  t=(2+2*u-w)%p
  if t not in ra or t<=w:continue
  z,D,n,C,rw=evalpair(w,t);assert rw(n(n(D)))==0
  M=[rw(z)];v=z
  for k in range(4):v=C(v);M.append(rw(v))
  ks=[(u-2)**2*(u*u-4*u+2),(u-2)*(u-1)*(u*u-3*u+1),2*u*(u-2)*(u-1)**2,6*u*u*(u-1)**2,24*u**4]
  assert M[0] and all((a*ks[0]-b*M[0])%p==0 for a,b in zip(M,ks))
  tests+=1;zero+=not all(z)
  if all(z):
   d2=rw([d*d*inv(v)%p for d,v in zip(D,z)]);assert (d2==0)==((w*t*den-num)%p==0);posit+=d2==0
  tt=next(x for x in ra if x not in [w,t])
  z2,D2,n2,C2,rw2=evalpair(w,tt);assert rw2(n2(n2(D2)))!=0
 assert zero==1
 print('literal projective',p,u,tests,'complementary pairs and noncomplement controls,',zero,'actual starting-weight-zero pair,',posit,'ordinary square pairs')
if __name__=='__main__':
 for u in [35,13,10]:run(73,u)
 S=json.loads(Path(__file__).with_name('phase.json').read_text());f=S['f150']
 for p,u in [(73,35),(71,58),(71,13)]:assert len(f)==151 and f[-1]%p and sum(a*pow(u,i,p) for i,a in enumerate(f))%p==0 and sum(i*a*pow(u,i-1,p) for i,a in enumerate(f) if i)%p
 print('three independent simple reductions of the stored original irreducible ratio')
