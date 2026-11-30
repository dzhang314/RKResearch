from functools import reduce
from math import gcd,lcm,prod
import origin as o
from flint import fmpz_poly as P,fmpz_mpoly_ctx as ZC
X=P([0,1]);phi=P([2,-1,-4,1]);T=ZC.get(('g','s'))
def comps(q):
 d=q.to_dict();n=lcm(*(int(v.q) for v in d.values()));a=[{} for i in range(q.degrees()[2]+1)]
 for (g,s,u),e in d.items():a[u][g,s]=int(e.p)*(n//int(e.q))
 return [T.from_dict(z) for z in a]
def height(fs,i,j):
 f,h=fs[i],fs[j];A,B=map(comps,(f,h));n,m=f.degrees()[1],h.degrees()[1];ud=m*f.degrees()[2]+n*h.degrees()[2];xs=[];ys=[];zero=T.constant(0)
 for z in range(ud+20):
  a,b=[sum((p*z**k for k,p in enumerate(q)),zero) for q in (A,B)]
  if a.degrees()[1]!=n or b.degrees()[1]!=m:continue
  rr=a.resultant(b,1);v=rr.to_dict();out=P([int(v.get((k,0),0)) for k in range(rr.degrees()[0]+1)]);xs.append(z);ys.append(out)
  if len(xs)%10==0 or len(xs)==1:print('height interpolation',i,j,len(xs),out.degree(),flush=True)
  if len(xs)==ud+2:break
 assert len(xs)==ud+2;nodes=xs[:-1];allq=reduce(lambda a,b:a*(X-b),nodes,P([1]));ds=[prod(x-y for y in nodes if y!=x) for x in nodes];den=lcm(*map(abs,ds));outs=[P([]) for i in range(3)];hold=P([])
 for x,val,d in zip(nodes,ys[:-1],ds):
  q,r=divmod(allq,X-x);assert r.is_zero();l=q%phi;fac=den//d;hold+=val*(fac*q(xs[-1]))
  for k in range(3):outs[k]+=val*(fac*l[k])
 assert hold==ys[-1]*den
 content=reduce(gcd,(int(z.content()) for z in outs));out=[z//content for z in outs];print('exact height',i,j,[(z.degree(),max(int(c).bit_length() for c in z.coeffs())) for z in out],flush=True)
 return out
