"""Alternate all-four minors, exact two-variable gamma slices, finite prime probes for the entire main resultant."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from functools import reduce
from flint import fmpz_mpoly_ctx as ZZ,fmpz_poly as Z,nmod_poly as FP,fmpz_mod_mpoly_ctx as MC
import json
D=Path(__file__).resolve().parent
du=SourceFileLoader('doubleRankRootedH',str(D.parent/'sdirk-eight-depth-nine-rank-loss-three-vertical-curves/direct.py')).load_module();lit=du.lit
def qraw():
 T=ZZ.get(('g','u','v'));g,u,v=T.gens()
 def local(s,rev):
  b=1+2*s-s*s;k=4*s-b*(2-s);t=k*(1+4*s-4*s*s)+4*s*s*(3*s-2);q=k*b*t;xs=[g*(1+i*s)for i in range(3)];L=lambda x:70*x**4-140*x**3+90*x*x-20*x+1
  if rev:xs=[1-x for x in xs]
  def fit(d):
   y=[[xs[(i+1)%3]*xs[(i+2)%3],-xs[(i+1)%3]-xs[(i+2)%3],1]for i in range(3)];return [sum((1,-2,1)[i]*d[i]*y[i][j]for i in range(3))for j in range(3)]
  return fit([q*L(xs[0]),k*t*L(xs[1]),k*k*b*L(xs[2])]),fit([q,q*b,t*t*b])
 a,b=local(u,False);x,y=local(v,True);det=lambda *cols:lit.old.det(list(zip(*cols)))
 ans=[]
 for z in (det(a,b,y),det(x,b,y),det(x,a,y),det(x,a,b)):
  # Factor classification independent of repeated divisions in primary.
  mixed=[(f,k)for f,k in z.factor()[1]if f.degrees()[1]>0 and f.degrees()[2]>0];assert len(mixed)==1 and mixed[0][1]==1;ans.append(mixed[0][0])
 T3=ZZ.get(('g','S','P'))
 def sym(w):
  n=ZZ.get(('u','v'));x,y=n.gens();items={};d=w.to_dict()
  for i in range(w.degrees()[0]+1):
   h=n.from_dict({(j,k):v for(l,j,k),v in d.items()if l==i})
   while not h.is_zero():
    (j,k),v0=next(iter(h.terms()));assert j>=k;items[i,j-k,k]=v0;h-=v0*(x+y)**(j-k)*(x*y)**k
  z=T3.from_dict(items);return z//z.content()
 h=ans[0]+ans[1];q,t=divmod(ans[0]-ans[1],u-v);assert t.is_zero();return [sym(h),sym(q)]
def slices(f,h):
 c0,c1=f.degrees(),h.degrees();cap=c0[0]*c1[2]+c1[0]*c0[2];P=ZZ.get(('s','r'));ts=[]
 def table(z):
  dz,ds,dr=z.degrees();d=z.to_dict();return {(j,k):Z([d.get((i,j,k),0)for i in range(dz+1)])for j in range(ds+1)for k in range(dr+1)}
 a,b=map(table,(f,h))
 for x in range(2,cap+3):
  q,w=[P.from_dict({k:v(x)for k,v in d.items()})for d in (a,b)];assert q.degrees()[1]==c0[2]and w.degrees()[1]==c1[2];ts.append(q.resultant(w,1).to_dict())
 nd=max(max(int(j)for (j,k)in t)for t in ts);r={}
 for j in range(nd+1):
  g=lit.old.B.interpolate([int(t.get((j,0),0))for t in ts])
  for i,k in enumerate(g):
   if k:r[i,j]=k
 C=ZZ.get(('g','s'));z=C.from_dict(r);return z//z.content()
def calc(p,C,W):
 P=MC.get(('g','s'),p);conv=lambda f:P.from_dict({k:int(v)%p for k,v in f.to_dict().items()});c=conv(C);res=[]
 for a in W:
  U=c.resultant(conv(a),1);d=U.to_dict();res.append(FP([int(d.get((i,0),0))for i in range(U.degrees()[0]+1)],p))
 return res
def large(p,C,R,fr):
 def table(F):
  d=F.to_dict();m,n=F.degrees();return [FP([int(d.get((i,j),0))%p for i in range(m+1)],p)for j in range(n+1)]
 a,b=map(table,(C,R));m=len(a)-1;n=len(b)-1;cap=C.degrees()[0]*n+R.degrees()[0]*m;assert cap<p
 for x in range(cap+1):
  H,K=[FP([u(x)for u in w],p)for w in [a,b]];i,j=H.degree(),K.degree()
  if min(i,j)<0 or(i<m and j<n):z=0
  else:z=int(H.resultant(K))*(pow(int(H[i]),n-j,p)if i==m else (-1)**(n*(m-i))*pow(int(K[j]),m-i,p))
  assert z%p==int(fr(x))
 return cap+1
def run():
 (e0,e1),h=qraw(),du.source();print('independently reconstructed two primitive symmetric quartic minors and four literal fourth-clock minor inputs')
 w=slices(e0,e1);a=[f for f,k in w.factor()[1]if f.degrees()[1]];C=next(v for v in a if v.degrees()==(4,3));M=next(v for v in a if v.degrees()==(52,28));W=[slices(x,y)for x,y in [(e0,h[0]),(e1,h[0]),(e0,h[1]),(e1,h[1])]]
 assert [q.degrees()for q in W]==[(134,72),(134,63),(192,96),(192,84)];print('five full original projected polynomial sections from independent exact bivariate pi elimination and complete gamma interpolation')
 for rec in json.loads((D/'controls.json').read_text()):
  p=rec['p'];c=C if rec['curve']=='small'else M;rr=calc(p,c,W);assert [list(map(int,r))for r in rr]==rec['rr'];s=FP(rec['strict'],p);assert reduce(lambda a,b:a.gcd(b),[s,*rr[1:]]).is_one();print(rec['curve'],p,'four complete literal resultant arrays match and strict gcd is one')
 p=12503
 for curve,c,val,deg,k in [('small',C,26,662,0),('main',M,310,7394,1)]:
  rr=calc(p,c,W);x=FP([0,1],p);b,t=divmod(rr[0],x**val*FP([-1,6],p)**k);assert t.is_zero()and b[0]and rr[0].degree()==deg and reduce(lambda a,b:a.gcd(b),[b,*rr[1:]]).is_one()
  dim=[large(p,c,y,r)for y,r in zip(W,rr)];print(curve,'independent third place',p,'full scalar Sylvester sections',dim,'strict degree and leading/constant preserved, complete gcd one',flush=True)
if __name__=='__main__':run()
