"""Exact original K[y] tensor and homogeneous degree/coefficients; three full-degree reduced eta resultants."""
from system import *
from hashlib import sha256
import json
F=data.field
def main():
 C=F.C;o,e=C(0),C(1);q,u=C(F.q),C(F.u);y=F.z
 def ex(f,h):
  a,r=C.euclidean_divrem(f,h);assert r.is_zero()and a*h==f;return a
 mat=true2(q,u,y,C,lambda a:e/a,ex);keep=tuple((0,1,2,4,5));S=wedge(mat,keep,e,o)
 ds=[[max(F.dg(f)for e in row[3*k:3*k+3]for f in e)for k in (0,1)]for row in mat]
 assert ds==[[2,1],[2,1],[2,1],[6,5],[2,1],[2,1]]
 assert all(len(f)==11 and max(F.dg(z)for z in f)==15 and F.dg(f[-1])>=0 for f in S)
 print('original six homogeneous row y-degrees by tau power',ds,'five fixed rows; all three original Segre wedges bi-degree (15,10), padded resultant cap 300')
 from wide import Bi,reducer
 places=data.places[:2];B=reducer(places);hash0=sha256()
 def red(f):
  rr=[[]for _ in places]
  for a in F.coef(f):
   hash0.update(repr(a).encode()+b';')
   for v,r in zip(B(Bi({(0,0):a})),rr):r.append(int(v[0])if v else 0)
  hash0.update(b'|');return rr
 cm=[[[red(f)for f in e]for e in row]for row in mat];cs=[[red(v)for v in vals]for vals in S]
 print('all 72 original coefficients and 33 wedge coefficients, original field coefficient sha256',hash0.hexdigest())
 Z={}
 for k,(p,q,u)in enumerate(places):
  MM=[[[f[k]for f in e]for e in r]for r in cm];ww=[[f[k]for f in row]for row in cs];cn=lambda v:PP([v],p);var=PP([0,1],p);iv=lambda a:cn(pow(int(a[0]),-1,p))
  def ex(f,h):
   a,r=divmod(f,h);assert not r;return a
  modmat=true2(cn(q),cn(u),var,cn,iv,ex);modw=wedge(modmat,keep,cn(1),cn(0));assert modmat==[[[PP(f,p)for f in v]for v in r]for r in MM] and modw==[[PP(f,p)for f in row]for row in ww]
  ca=MC.get(('y','eta'),p);ws=[ca.from_dict({(j,k):int(a)for k,f in enumerate(row)for j,a in enumerate(f)if a})for row in ww];assert all(f.degrees()==(15,10)for f in ws)
  prs=[]
  for a,b in combinations(ws,2):
   d=a.resultant(b,'eta').to_dict();assert all(k==0 for j,k in d);rr=PP([int(d.get((j,0),0))for j in range(301)],p);assert rr.degree()==300;prs.append(rr)
  g=reduce(lambda a,b:a.gcd(b),prs);parts=sorted([(list(map(int,f)),m)for f,m in g.factor()[1]],key=lambda t:(len(t[0]),t[0]))
  assert all(m in (1,4) for f,m in parts) and [sum(len(f)-1 for f,e in parts if e==m)for m in (1,4)]==[90,45]
  Z[str(p)]=dict(q=q,mat=MM,wedges=ww,parts=parts);print(p,'all reductions equal; all three resultants attain original upper bound 300, common gcd 270 = 90 simple plus 45 quadruple degrees')
 st=json.dumps(Z,sort_keys=True,separators=(',',':'))+'\n';fp=here/'projection.json'
 if '--emit'in sys.argv:fp.write_text(st)
 else:assert st==fp.read_text()
if __name__=='__main__':main()
