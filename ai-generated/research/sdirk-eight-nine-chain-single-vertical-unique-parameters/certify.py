"""Compute four selected polynomial minors from the original singly vertical pencil."""
from functools import reduce
from pathlib import Path
from importlib.util import spec_from_file_location,module_from_spec
from itertools import combinations
from flint import fmpz_poly as Z
import argparse,json,hashlib

r=Path(__file__).resolve().parent
p=r.parent/'sdirk-eight-depth-nine-no-vertical-ends/pencil.py'
assert hashlib.sha256(p.read_bytes()).hexdigest()=='55f68b3cececd462a680ab6800828cdb8a428539418758d9fc47085654b3cea7'
s=spec_from_file_location('single_vertical_original',p);m=module_from_spec(s);s.loader.exec_module(m)
X=Z([0,1])
W={1:[([0,1,3,5,7,8,9,10,11],[0,1,2,3,4,5,6,7,9]),
      ([0,3,4,5,6,7,9,10,11],[0,1,2,3,4,5,6,8,9])],
   2:[([1,3,4,5,6,7,8,9,11],[0,1,2,3,4,5,7,8,9]),
      ([0,1,2,3,4,7,8,9,11],[0,1,2,3,4,6,7,8,9])]}

def det(A):
 a=[list(row)for row in A];n=len(a);prev=Z([1]);sign=1
 for k in range(n-1):
  j=next((j for j in range(k,n)if a[j][k]),None)
  if j is None:return Z([])
  if k!=j:a[k],a[j]=a[j],a[k];sign=-sign
  pivot=a[k][k]
  for i in range(k+1,n):
   for j in range(k+1,n):
    a[i][j],rem=divmod(pivot*a[i][j]-a[i][k]*a[k][j],prev);assert not rem
  prev=pivot
 return sign*a[-1][-1]

def phase(x):
 e,_=m.build(m.g,x,m.v,m.a)
 assert [s.degrees()[2]for s in e]==[1,1,1]
 delta=[m.rb(e[i].resultant(e[j],2))for i,j in combinations(range(3),2)]
 k={1:688128,2:462422016}[x];fac=k*m.gg**(2*x+2)*m.bv**3*(m.bv-1)**2*(m.bv-2)
 assert fac==reduce(lambda a,b:a.gcd(b),delta)
 H=[a//fac for a in delta];assert all(a*f==d for a,f,d in zip(H,[fac]*3,delta))
 c=[[Z([h.to_dict().get((i,j),0)for i in range(1+h.degrees()[0])])for j in range(7)]for h in H]
 assert all(h.degrees()[1]==6 for h in H)
 a=[[Z([])]*j+row+[Z([])]*(3-j)for row in c for j in range(4)]
 out=[];raw=[]
 for rows,cols in W[x]:
  d=det([[a[i][j]for j in cols]for i in rows]);assert d
  cont=int(d.content())*(1 if d.leading_coefficient()>0 else -1)
  prim=d//cont;v=next(i for i,z in enumerate(prim)if z)
  out.append({'rows':rows,'columns':cols,'content':cont,'primitive':list(map(int,prim)),'valuation':v})
  raw.append(prim)
 bound=min(t['valuation']for t in out);assert raw[0].gcd(raw[1])==X**bound
 sizes=[z.degree()for z in raw]
 print('vertical phase',x,': original affine gates, primitive common-point sextics',
       [tuple(h.degrees())for h in H],'; minor degrees',sizes,'orders',[z['valuation']for z in out],'; primitive gcd g^'+str(bound))
 return {'x':x,'scalar':k,'sextics':[[list(map(int,p))for p in row]for row in c],'minors':out}

if __name__=='__main__':
 ap=argparse.ArgumentParser();ap.add_argument('--write',type=Path);opt=ap.parse_args()
 data=json.dumps([phase(1),phase(2)],separators=(',',':'))+'\n'
 if opt.write:opt.write.write_text(data)
 else:assert (r/'minors.json').read_text()==data
 print('original sextics and four division-checked minor coefficient lists',len(data),'bytes SHA256',hashlib.sha256(data.encode()).hexdigest())
