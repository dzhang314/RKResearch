"""Cross-check the genuinely inverted square and the old cofactor convention.
The native occurrence of MW=I does not depend on the convention comparison."""
from pathlib import Path
from io import StringIO
from contextlib import redirect_stdout
import importlib.util,sys,os
import inverse as new
R=Path(os.environ.get('RK_RESEARCH_DIR',Path(__file__).resolve().parent.parent))
oldfile=R/'sdirk-eight-single-vertical-original-reconstructed-square'/'whole-model.py'
sp=importlib.util.spec_from_file_location('oldmodel',oldfile);old=importlib.util.module_from_spec(sp);sp.loader.exec_module(old)
def audit(u,dst):
 D,vs,es,M,W=new.make(u,dst,write=False)
 vals=[];m=old.m;rows=[];cr=m.cramer
 def watch(A,B):
  r=cr(A,B);rows.append(r[1]);return r
 m.cramer=watch
 try:
  with redirect_stdout(StringIO()):v,a,x,_=m.phase(u,1009,lambda numerators,*_:vals.extend(numerators))
 finally:m.cramer=cr
 F=m.Fr;g=F([0,1]);t=g*v
 def poly(y,cs):
  f=F(0)
  for c in reversed(cs):f=F(c)+y*f
  return f
 w,b,k=[poly(v,[poly(g,l)for l in c])for c in old.hop_cells(u)];N=old.scalar_model(g,t,a,x,-(b+a*k),w,m.solve)
 c=[g,g+t,g+2*t,a,x]
 b2=1+2*v-v*v;adj=m.solve(4*v-b2*(2-v),2*t*(3*v-2));raw=[[],[t],[2*t-adj,adj],*rows]
 n,C,_,E,d,_=m.grade(g,v,c,raw);unit=[F(1)]*5
 arch=[E(k)for k in (unit,c,C(c),n(n(unit)))]+[[z*z for z in d]]
 det=m.determinant(list(map(list,zip(*arch))))
 assert det.n==vals[19] and det.d.gcd(m.D)==1 and det.n.gcd(m.D)==1
 for i in range(5):
  for j in range(5):
   p=arch[j][i]*(4 if j==4 else 1)
   assert p.d.gcd(D)==1 and (M[i][j]*p.d-p.n)%D==0
 assert (new.determinant(M,D)*det.d-4*det.n)%D==0
 print('phase',u,'all 25 inverted entries equal the independent original-square entries; determinant times archived unit denominator equals four times protected ordinal 19')
if __name__=='__main__':
 for u in (1,2):audit(u,Path(sys.argv[1]))
