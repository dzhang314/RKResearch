"""Independent calibrated five-stage masses at two tau sections and external interpolation in the true mate."""
from pathlib import Path
import importlib.util,json
here=Path(__file__).resolve().parent;src=here.parent/'sdirk-nine-seven-edge-third-signed-zero-unique-sink-match'/'direct.py'
ss=importlib.util.spec_from_file_location('literal_mass',src);m=importlib.util.module_from_spec(ss);ss.loader.exec_module(m)
def read_all(W,y):
 o,e,I=W.o,W.e,W.I;read,_=W.old(I,y,'25');tail=W.h(I,y)[5];lo,hi=W.k(-2),W.k(3)
 def delta(t):
  b=tail(t)[1];a,v,_,_=read(t,[e])[2];return v-m.ev(b,I)*a
 d0,d1=delta(lo),delta(hi);s=(d1-d0)/(hi-lo);b=d0-lo*s
 def lifts(a,c):
  t=(c-a)/(hi-lo);return s*(a-lo*t)-b*t
 rows=[];As=[]
 for E in ([e],[o,e],[o,o,e]):
  a,c=read(lo,E),read(hi,E);assert a[2][0]==c[2][0];As.append(a[2][0])
  rows.append([[lifts(a[j][k],c[j][k])for k in (2,3)]for j in (0,1,3,4)])
 out=[]
 for pivot in range(3):
  Z=[[As[pivot]*rows[t][j][k]-As[t]*rows[pivot][j][k]for k in range(2)for t in range(3)if t!=pivot]for j in range(4)]
  out+=[m.determinant(Z)]+[m.segres(Z[:j]+Z[j+1:])for j in range(4)]
 return out
def test(p,q,u,D):
 W=m.World(p,q,u,False);V=m.World(p,q,u,True);xx=[];yy=[]
 for t in range(p):
  try:out=read_all(W,W.k(t))
  except ArithmeticError:continue
  if len(xx)<3:assert out==read_all(V,V.k(t))
  xx.append(t);yy.append(list(map(int,out)))
  if len(xx)==50:break
 assert len(xx)==50;F=[m.interpol(xx[:-1],list(z[:-1]),p)for z in zip(*yy)];assert [int(f(xx[-1]))for f in F]==yy[-1]
 d=m.PP([-3*q,1],p)**11;FF=[divmod(f,d)for f in F];assert all(not r for _,r in FF);Q=[a for a,r in FF]
 t=D['t'];g=sum((f*pow(t,j,p)for j,f in enumerate(Q[1:])),m.PP([],p));assert Q[0]==m.PP(D['f'],p)and g==m.PP(D['g'],p) and Q[0].gcd(g).is_one()
 print(p,len(xx),'literal mate samples, two displaced fifth gauges and all three exact fourth pencils; independent degree 48 interpolation with spare point, complete divided witness')
if __name__=='__main__':
 box=json.loads((here/'controls.json').read_text())
 for p,q,u in ((233,85,86),(1009,277,440)):test(p,q,u,box[str(p)])
