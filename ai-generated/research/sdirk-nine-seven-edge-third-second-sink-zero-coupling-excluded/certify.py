"""Two original determinants and every complete quotient coefficient at four split places."""
from coupling import *
from hashlib import sha256
import json
F=data.field
def main():
 C=F.C;q=C(F.q);u=C(F.u);y=F.z;iv=lambda a:C(1)/a;h=(y-3*q)**9
 assert not ((7*F.q)**3-6*(7*F.q)**2+3*7*F.q+4).is_zero()
 fs=pair(q,u,y,C,iv);qs=[]
 for p0,z in zip((27,39),fs):
  f,r=C.euclidean_divrem(z,h);assert r.is_zero()and f*h==z and F.dg(z)==p0;qs.append(f)
  print('original K raw/paid/residual degrees',p0,9,F.dg(f),'complete coefficient sha256',sha256((';'.join(map(repr,F.coef(f)))).encode()).hexdigest())
 from wide import Bi,reducer
 red=reducer(data.places);values=[[[]for f in qs]for p in data.places]
 for j,z in enumerate(qs):
  for a in F.coef(z):
   for k,cc in enumerate(red(Bi({(0,0):a}))):values[k][j].append(int(cc[0])if cc else 0)
 rr={}
 for k,(p,qa,ua)in enumerate(data.places):
  cc=lambda a:NP([a],p);iv=lambda z:cc(pow(int(z[0]),-1,p));y=NP([0,1],p);f,g=pair(cc(qa),cc(ua),y,cc,iv);h=(y-3*qa)**9
  f,r=divmod(f,h);g,s=divmod(g,h);assert not r and not s and f.degree()==18 and g.degree()==30 and [f,g]==[NP(v,p)for v in values[k]];z,A,B=f.xgcd(g);assert z.is_one() and f*A+g*B==z
  rr[str(p)]={h:list(map(int,a))for h,a in zip(('f','g','a','b'),(f,g,A,B))}
  print(p,'all original quotient coefficients and leading units, Bezout degrees',f.degree(),g.degree(),A.degree(),B.degree())
 out=json.dumps(rr,sort_keys=True,separators=(',',':'))+'\n';dest=Path(__file__).with_name('controls.json')
 if '--emit'in sys.argv:dest.write_text(out)
 else:assert dest.read_text()==out
if __name__=='__main__':main()
