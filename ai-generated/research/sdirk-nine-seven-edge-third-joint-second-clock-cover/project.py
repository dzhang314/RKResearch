"""Rebuild all five-row projective products on the entire exact grid at both good places."""
from original import dataset,PL,here
from poisson import *
from collections import Counter
from functools import reduce
import json,gzip
N=4096
def evaluate(A,x):return [[[[int(t(x))for t in d]for d in c]for c in r]for r in A]
def run(p,q,u,A,Q,emit):
 w=next(g for i in range(2,300)if pow(g:=pow(i,(p-1)//N,p),N//2,p)==p-1);out=[]
 for j in range(N):
  x=pow(w,j,p);out.append(project(p,evaluate(A,x),evaluate(Q,x)))
 bad=[i for i,v in enumerate(out)if isinstance(v,str)];bprod=prod((P([-pow(w,i,p),1],p)for i in bad),start=P([1],p));ef=fft(list(map(int,bprod))+[0]*(N-len(bprod)),w,p);print('complete raw Poisson sections',p,len(out)-len(bad),'erasures',sorted(Counter(out[i]for i in bad).items()),flush=True)
 caps=[12*210+60*sum((2,2,2,8,1,2)[i]for i in ix)-780 for ix in combinations(range(6),5)];assert max(caps)+len(bad)<N;cs=[]
 for j,cap in enumerate(caps):
  t=[(0 if isinstance(v,str)else v[j]*ef[i]%p)for i,v in enumerate(out)];a=fft(t,pow(w,-1,p),p);H,r=divmod(P(a,p)*pow(N,-1,p),bprod);assert r.is_zero()and H.degree()<=cap;cs.append(H)
 assert [a.degree()for a in cs]==[2640,2640,2280,2580,2580,2580]and caps[2]==2280
 for x in (2,13,41,89,121,987):
  ref=project(p,evaluate(A,x),evaluate(Q,x))
  if not isinstance(ref,str):assert ref==[int(f(x))for f in cs]
 g=reduce(lambda a,b:a.gcd(b),cs);assert g.degree()==536;hh=[(f,k)for f,k in g.factor()[1]];assert set(k for f,k in hh)=={1,24}and sum(f.degree()for f,k in hh if k==24)==3 and sum(f.degree()for f,k in hh if k==1)==464
 print('original degree caps, certified residue degrees and full common support',p,caps,[a.degree()for a in cs],sorted((f.degree(),k)for f,k in hh),flush=True)
 data=json.dumps([list(map(int,f))for f in cs],separators=(',',':')).encode();loc=here/('projection-'+str(p)+'.json.gz')
 if emit:loc.write_bytes(gzip.compress(data,mtime=0))
 else:assert gzip.decompress(loc.read_bytes())==data
def main():
 for args,(A,Q)in zip(PL,dataset()):run(*args,A,Q,'--emit'in sys.argv)
if __name__=='__main__':main()
