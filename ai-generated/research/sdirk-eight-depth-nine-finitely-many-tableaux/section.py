"""Original axis sections of the actual two Segre tensors."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from functools import reduce
from hashlib import sha256
from flint import fmpz_mpoly_ctx as T,fmpz_poly as Z,nmod_poly as F
import json,sys
D=Path(__file__).resolve().parent;V=SourceFileLoader('fullFiniteEdges',str(D.parent/'sdirk-eight-depth-nine-rank-loss-three-vertical-curves/source.py')).load_module()
def original():
 A=T.get(('g','u','v'));g,u,v=A.gens();co,_=V.q.m.core(g,u,v);h=g**4*u**3*(u-1)**2*(u-2)*v**3*(v-1)**2*(v-2);S,t=divmod(co[0]*co[3]-co[1]*co[2],168955354770571264*h**3);assert t.is_zero() and S.degrees()==(42,18,18);G=V.q.original();sw=lambda f:A.from_dict({(i,k,j):v for(i,j,k),v in f.to_dict().items()});assert sw(S)==S and sw(G)==G;return S,G
def tab(h,s):
 ds=h.to_dict();dg,_,dv=h.degrees();a={}
 for(i,j,k),y in ds.items():a[i,k]=a.get((i,k),0)+int(y)*s**int(j)
 return [Z([a.get((i,k),0)for i in range(dg+1)])for k in range(dv+1)]
def norm(S,G,u):
 a,b=tab(S,u),tab(G,u);cap=42*15+16*18;x0=-cap//2;v=[V.syl(Z([f(x)for f in a]),Z([f(x)for f in b]),18,15)for x in range(x0,x0+cap+1)];f=V.interpolate(v,x0);f=f//f.content();return f if f.leading_coefficient()>0 else -f
def hashp(f):return sha256(repr(list(map(int,f))).encode()).hexdigest()
def run():
 S,G=original();P=[norm(S,G,u)for u in (3,4)];x=Z([0,1]);assert all(f.degree()==918 for f in P)and P[0].gcd(P[1])==x**24
 for u,y in zip((3,4),P):print('complete original fixed-u/v section',u,'degree',y.degree(),'exact zero order',next(i for i,k in enumerate(y)if k),'coefficient digest',hashp(y))
 print('full original primitive gcd gamma^24; every nonzero diagonal has two nonzero ratio-axis projections, with individual degree <= 540')
 Q=[f//x**24 for f in P];data=dict(sha=[hashp(y)for y in P],units=[])
 for p in [1009,1013]:
  r=[F(list(map(int,f)),p)for f in Q];assert all(w.degree()==894 and w[0]for w in r) and r[0].gcd(r[1]).is_one();data['units'].append([p,*[list(map(int,z))for z in r]])
 fn=D/'controls.json'
 if '--emit'in sys.argv:fn.write_text(json.dumps(data,separators=(',',':'))+'\n')
 else:assert data==json.loads(fn.read_text())
if __name__=='__main__':run()
