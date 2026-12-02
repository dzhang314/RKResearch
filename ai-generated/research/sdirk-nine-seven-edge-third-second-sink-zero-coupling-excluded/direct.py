"""Independent scalar original-mass solves and two layers of external interpolation."""
from pathlib import Path
import importlib.util,itertools,json
here=Path(__file__).resolve().parent;src=here.parent/'sdirk-nine-seven-edge-third-signed-zero-unique-sink-match'/'direct.py'
s=importlib.util.spec_from_file_location('fullmass',src);m=importlib.util.module_from_spec(s);s.loader.exec_module(m)
def determinants(W,y):
 e,o,I,c=W.e,W.o,W.I,W.c;read,_=W.old(I,y,'25');H,U,w,D,Y,_=W.h(I,y);uc=m.ev(U,c);guards=[e,e,e,m.ev(W.L[3],y),uc-w*m.ev(W.L[3],c)]
 # At c the other direct engine returns U(c) times W, while the source uses F3_c=U(c)/w.
 guards[4]/=w
 tau=list(map(W.k,(-2,0,1,3)));samples=[]
 for t in tau:
  vals=[read(t,E)for E in ([e],[o,e],[o,o,e])];mat=[[g*each[i][1]for each in vals]for i,g in enumerate(guards)]
  samples.append([m.determinant([mat[j]for j in ii])for ii in itertools.combinations(range(5),3)])
 coeff=[m.solve([[t**i for i in range(4)]for t in tau],list(col))for col in zip(*samples)]
 tri=list(itertools.combinations(range(5),3))
 return [m.determinant([v for v,t in zip(coeff,tri)if k not in t])for k in (3,4)]
def go(p,q,u,box):
 W=m.World(p,q,u,False);V=m.World(p,q,u,True);xx=[];vv=[]
 for i in range(p):
  try:ds=determinants(W,W.k(i))
  except ArithmeticError:continue
  if len(xx)<2:assert ds==determinants(V,V.k(i))
  xx.append(i);vv.append(list(map(int,ds)))
  if len(xx)==41:break
 vals=[m.interpol(xx[:-1],list(z[:-1]),p)for z in zip(*vv)];assert [int(v(xx[-1]))for v in vals]==vv[-1]
 q0=m.PP([-3*q,1],p)**9;fs=[divmod(v,q0)for v in vals];assert all(not r for _,r in fs);f,g=[z for z,r in fs]
 assert f==m.PP(box['f'],p)and g==m.PP(box['g'],p)and f.gcd(g).is_one()
 print(p,len(xx),'old physical quintuple calibrations, four affine fifth tests, full original 27/39 interpolation with extra sample and both divided projections')
if __name__=='__main__':
 rc=json.loads((here/'controls.json').read_text())
 for p,q,u in ((233,85,86),(1009,277,440)):go(p,q,u,rc[str(p)])
