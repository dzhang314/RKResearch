"""One original first-unshared fifth compatibility for rank-two quartic."""
from pathlib import Path
from math import prod
from hashlib import sha256
import os,sys
base=Path(os.environ.get("RK_SHIFTED_FIFTH",str(Path(__file__).resolve().parent.parent/"erk12-f8-two-old-eleven-scalar-shifted-fifth")))
assert sha256((base/"MANIFEST.sha256").read_bytes()).hexdigest()=="7d14b3f7528deb03f14a63c3195b2c5ecfb99404891900a6d257442116b28c15"
for l in (base/"MANIFEST.sha256").read_text().splitlines():
 h,k=l.split()
 assert sha256((base/k).read_bytes()).hexdigest()==h
sys.path.insert(0,str(base))
from shifted_fifth import solve,dot
from shifted_mesh import fr,det
from polys import ar

def setup(F,y,rat,rho):
 o,z=F(1),F(0);s,u,t,r=y[1:5]
 f,ls,lp=fr(rho,s)
 D=lambda x:x*(x-1)
 H=[(v-rho)/((1-rho)*g)for v,g in zip(y,rat)]
 D4=[[v*D(v),D(v),h-v]for v,h in zip(y,H)]
 src=[v**2*D(v)for v in y]
 obs=[(v-1)*h for v,h in zip(y,H)]
 Gamma=[[],[]]
 def targ(y):
  return [lp(y)*a+ls(y)*rat[1]*b for a,b in zip(f(o),f(s))]
 B=lambda y:y**4/4-y**5/5
 for j in (2,3,4):
  M=[list(x)for x in zip(*D4[1:j])]
  rhs=[a-rat[j]*b for a,b in zip(targ(y[j]),f(y[j]))]
  Gamma.append(solve(M[:j-1],rhs[:j-1]))
 g0=[]
 for i,gi in enumerate(Gamma):
  g0.append([rat[i]*B(y[i])+dot(gi,src[1:]),dot(gi,obs[1:])])
 from math import prod
 lag=lambda j,X:prod((X-u)/(y[j]-u)for i,u in enumerate(y[:4])if i!=j)
 A0=[row+[bb,cc]for row,bb,cc in zip(D4[1:5],src[1:5],obs[1:5])]
 M=[list(v)for v in zip(*A0)]
 def rhs(j):
  yy,g=y[j],rat[j]
  a=[r-g*v for r,v in zip(targ(yy),f(yy))]
  a.extend(sum(g0[i][k]*lag(i,yy)for i in range(4))for k in range(2))
  a[3]-=g*B(yy)
  return a
 return M,rhs,g0,Gamma

def reduced(F,M,b):
 a=solve(M[:4],b[:4])
 d=dot(M[4],a)
 return b[4]-d,d,a

if __name__=='__main__':
 from shifted_exact import Xy,p,g,H,R,W
 M,rhs,*_=setup(R,[x/p for x in Xy[:9]],[q/g[0]for q in g[:9]],H)
 assert 0 not in det(M[:4])
 print('true 5×4 unshared matrix pivot determinant',det(M[:4]).str(15,radius=False))
 Q=solve([list(row)for row in zip(*M[:4])],M[-1])
 z=R(0)
 Df=[z,z,(Q[1]+Q[2])/2,(Q[0]-Q[1])/3,(Q[3]-Q[0])/4,-Q[3]/5]
 mul,lp,nd,ev,ip,J,dv=ar(R)
 ff=mul(nd([R(0),R(1)]),[v/p**k for k,v in enumerate(Df)])
 e=J(mul(ff,W))
 assert 0 in e and abs(e)<R("1e-66")
 for j in range(5,9):
  b=rhs(j);v,w,a=reduced(R,M,b)
  assert 0 not in v
  m=J(mul(ff,dv(W,Xy[j])))
  cp=v*g[0]/prod(Xy[j]-u for u in Xy[:5])
  assert 0 in m-cp and abs(m-cp)<R("1e-54")
  assert 0 not in m
  print('original unshared leftover',j,v.str(15,radius=False),'collision-free integral',m.str(12,radius=False))
