"""All fifteen original y-polynomials, their exactly paid collision factors, and complete place checks."""
from pool import *
from hashlib import sha256
import json
F=data.field
def main():
 C=F.C;q=C(F.q);u=C(F.u);y=F.z
 fs=family(q,u,y,C,lambda f:C(1)/f);h=(y-3*q)**11;Q=[];raw=[F.dg(v)for v in fs];assert raw==[30,46,46,40,48]*3
 for v in fs:
  f,r=C.euclidean_divrem(v,h);assert r.is_zero() and f*h==v;Q.append(f)
 print('original raw degrees',raw,'paid power 11; all fifteen original K[y] quotients sha256',sha256(('|'.join(';'.join(map(repr,F.coef(f)))for f in Q)).encode()).hexdigest())
 from wide import Bi,reducer
 red=reducer(data.places);Z=[[[]for f in Q]for k in data.places]
 for j,f in enumerate(Q):
  for c in F.coef(f):
   for k,v in enumerate(red(Bi({(0,0):c}))):Z[k][j].append(int(v[0])if v else 0)
 out={}
 for k,(p,q,u)in enumerate(data.places):
  cn=lambda a:NP([a],p);x=NP([0,1],p);iv=lambda f:cn(pow(int(f[0]),-1,p))
  div=[divmod(f,(x-3*q)**11)for f in family(cn(q),cn(u),x,cn,iv)];assert all(not r for f,r in div);fs=[f for f,r in div]
  assert fs==[NP(v,p)for v in Z[k]]and fs[0].degree()==19
  for t in range(1,200):
   g=sum((f*pow(t,i,p)for i,f in enumerate(fs[1:])),NP([],p));h,a,b=fs[0].xgcd(g)
   if h.is_one():break
  assert fs[0]*a+g*b==NP([1],p)
  rec={s:list(map(int,f))for s,f in zip(('f','g','a','b'),(fs[0],g,a,b))};rec['t']=t;out[str(p)]=rec
  print(p,'all fifteen complete reductions; first/companion/cofactor degrees',fs[0].degree(),g.degree(),a.degree(),b.degree(),'selector',t)
 st=json.dumps(out,separators=(',',':'),sort_keys=True)+'\n';file=here/'controls.json'
 if '--emit' in sys.argv:file.write_text(st)
 else:assert file.read_text()==st
if __name__=='__main__':main()
