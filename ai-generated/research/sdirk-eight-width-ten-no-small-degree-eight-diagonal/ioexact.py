from pathlib import Path
import gzip,json,hashlib
D=Path(__file__).resolve().parent;PRIMES=(786433,1179649);N=65536;CAP=(60804,61722)
def tape(p):
 groups={};res=[None]*N;bad={}
 with gzip.open(D/('global-'+str(p)+'.jsonl.gz'),'rt')as s:
  for l in s:
   i,w=json.loads(l);assert 0<=i<128 and i not in groups and len(w)==512;groups[i]=True
   for j,(r,c)in enumerate(w):
    assert (r is None)==(c is not None)
    if c is not None:bad[c]=bad.get(c,0)+1
    else:assert len(r)==2 and all(0<=x<p for x in r)
    res[i+128*j]=r
 assert len(groups)==128;return res,bad
def projected(p):
 with gzip.open(D/('projections-'+str(p)+'.json.gz'),'rt')as f:return json.load(f)
def digest(z):return hashlib.sha256(json.dumps(z,separators=(',',':')).encode()).hexdigest()
