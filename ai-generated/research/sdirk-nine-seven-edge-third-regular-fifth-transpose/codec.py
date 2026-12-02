"""Canonical compact exact coefficient storage. Every K[w] polynomial has one rational content and a matrix of primitive integer coefficients."""
from fractions import Fraction as F
from pathlib import Path
from functools import reduce,lru_cache
from math import gcd,lcm
import gzip,json,lzma
def save(P,vs,ps,example=False):
 cov=[];index={}
 def get(z):
  k=tuple(map(tuple,z))
  if k in index:return index[k]
  j=len(cov);index[k]=j;rows=[[F(x)for x in v]for v in z];d=lcm(*(y.denominator for row in rows for y in row));a=[[y.numerator*(d//y.denominator)for y in row]for row in rows];n=reduce(gcd,(abs(y)for row in a for y in row),0)or 1
  cov.append([str(F(n,d)),[[y//n for y in row]for row in a]]);return j
 def enc(m,dep):return [enc(t,dep-1)for t in m]if dep else get(m)
 mats={k:enc(z,4 if k in('fourth','t5','sinv')else 3)for k,z in vs.items()}
 mats['poles']=[get(z)for z in ps['polys']];out=dict(polys=cov,matrix=mats,input=ps['input'],profiles=ps['profiles'])
 P.write_bytes(lzma.compress(json.dumps(out,separators=(',',':')).encode(),preset=6,format=lzma.FORMAT_XZ))
def load(P=None):
 if P is None:P=Path(__file__).with_name('coefficients.json.xz')
 obj=json.loads(lzma.decompress(P.read_bytes()));v=obj['polys']
 @lru_cache(None)
 def pol(k):
  fac,a=v[k];c=F(fac);return [[str(c*y)for y in row]for row in a]
 def gen(a):return pol(a)if isinstance(a,int)else[gen(x)for x in a]
 return {k:gen(x)for k,x in obj['matrix'].items()},obj['input'],obj['profiles']
