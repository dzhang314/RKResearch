"""Characteristic-zero quotients, degree-preserving first members, full residual Bezout witnesses."""
from pathlib import Path
from hashlib import sha256
from sinks import *
import json,sys
F=data.field;C=F.C;x=F.z
def cp(a):return list(map(int,a))
def forms(p,q,u):
 R=lambda a:NP([a],p);iv=lambda f:(R(pow(int(f[0]),-1,p))if f.degree()==0 else None)
 return family(R(q),R(u),NP([0,1],p),R,iv)
def witness(fs):
 f=fs[0];g=fs[1]
 for t in range(1,200):
  g=sum((a*pow(t,j,f.modulus())for j,a in enumerate(fs[1:])),NP([],f.modulus()))
  h,A,B=f.xgcd(g)
  if h.is_one():assert f*A+g*B==h;return dict(t=t,f=cp(f),g=cp(g),A=cp(A),B=cp(B))
 raise ValueError('no combined companion')
def main():
 fam=family(C(F.q),C(F.u),x,C,lambda f:C(1)/f)
 wants=[[19,16,16,17,17,28,28,20,30,24,24,30,24,24,26],[20,31,31,25,33],[26,40,40,34,42]*3]
 for i,((gs,h),degs)in enumerate(zip(fam,wants)):
  assert [F.dg(g)for g in gs]==degs and F.dg(h)==[6,7,7][i]
  H=sha256()
  for f in gs:
   z,r=C.euclidean_divrem(f,h);assert r.is_zero() and z*h==f
   for c in F.coef(z):H.update(repr(c).encode()+b';')
   H.update(b'|')
  print(('45','24','25')[i],'original ranks/Segre degrees',degs,'paid degree',F.dg(h),'exact quotient coefficient sha',H.hexdigest())
 from wide import reducer,Bi
 red=reducer(data.places)
 # Check every actual original reduced coefficient, not only degree tables.
 G=[]
 for gs,h in fam:
  Q=[C.euclidean_divrem(f,h)[0]for f in gs]
  G.append([[[]for f in Q]for k in data.places])
  for j,f in enumerate(Q):
   for a in F.coef(f):
    vs=red(Bi({(0,0):a}))
    for k,v in enumerate(vs):G[-1][k][j].append(int(v[0])if v else 0)
 controls={}
 for k,(p,q,u)in enumerate(data.places):
  data0=[]
  for i,((gs,h),degs)in enumerate(zip(forms(p,q,u),wants)):
   Q=[divmod(f,h)for f in gs];assert all(not r for _,r in Q);Q=[z for z,_ in Q]
   assert all(z==NP(els,p)for z,els in zip(Q,G[i][k]));assert Q[0].degree()==degs[0]-[6,7,7][i]
   sat=Q[0]
   for z in Q[1:]:sat=sat.gcd(z)
   assert sat.is_one();cert=witness(Q);data0.append(cert)
  controls[str(p)]=data0
  print(p,'all three full original quotient families reduce coefficient by coefficient; first degrees',[len(v['f'])-1 for v in data0],'Bezout selectors',[v['t']for v in data0])
 ans=json.dumps(controls,sort_keys=True,separators=(',',':'))+'\n';out=Path(__file__).with_name('controls.json')
 if '--emit'in sys.argv:out.write_text(ans)
 else:assert out.read_text()==ans
if __name__=='__main__':main()
