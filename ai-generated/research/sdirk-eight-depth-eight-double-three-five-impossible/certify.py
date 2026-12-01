from pathlib import Path
from importlib.machinery import SourceFileLoader
from flint import nmod_poly as N
import json,os
from physical import run
R=Path(__file__).resolve().parent;a=SourceFileLoader('shortShape',str(R.parent/'sdirk-eight-depth-eight-double-three-five-short-prefix-quartic/algebra.py')).load_module()
def check(p,u,series,data):
 f=N(data['f150'],p);assert f.degree()==150 and not int(f(u)) and int(f.derivative()(u))
 def sp(P):
  d={}
  for (i,j),v in P.to_dict().items():d[int(i)]=(d.get(int(i),0)+int(v)*pow(u,int(j),p))%p
  return N([d.get(i,0) for i in range(max(d)+1)],p)
 q=a.B.from_dict({tuple(m):v for m,v in data['quartic']});Z=sp(q);assert Z.degree()==4
 G=Z
 for S in series:
  t=N([1],p)
  for s in S:t*=sp(s)
  G=G.gcd(t)
 assert G.degree()==1;g=int(G.roots()[0][0]);vvar=N([0,1],p)
 W=a.w.m.q.central('NNN',g,u,vvar);S=a.w.raw(3,g,u,vvar)[1];L=a.w.raw(5,g,vvar,u)[1];vv=W.gcd(S).gcd(L);assert W.degree()==3 and vv.degree()==1
 v=int(vv.roots()[0][0]);o=run(p,g,u,v);o.update(gGate=list(map(int,Z)),gGcd=list(map(int,G)),vGate=list(map(int,W)),vGcd=list(map(int,vv)))
 return o
if __name__=='__main__':
 ss=a.original();data=json.loads(a.pdir.read_text());r=[check(73,35,ss,data),check(83,53,ss,data)]
 j=Path(__file__).with_name('controls.json');v=json.dumps(r,sort_keys=True,separators=(',',':'))+'\n'
 if os.environ.get('RK8_EMIT')=='1':j.write_text(v)
 else:assert j.read_text()==v
 print('two independent complete number-field places; both genuine 3/5 placements and the singular original weighted-defect split excluded')
