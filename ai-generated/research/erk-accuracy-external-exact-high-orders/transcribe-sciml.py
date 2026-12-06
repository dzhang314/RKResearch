"""Optional provenance replay: extract exact numeric facts from a pinned source.

This is not an implementation copied from the library. It reads only rational
coefficient declarations in the exact-number specialization of two formulae.
No network is used by this script; pass the pinned publicly available source.
"""
from pathlib import Path
import re,sys,json
from algebra import Algebra,store,clocks,exact_weights
from core import Q,sha,dump,trees,fac
def extract(source):
 text=Path(source).read_text()
 out={}
 for label,p,s,digs in [('TanYam7',7,9,0),('TsitPap8',8,12,2)]:
  body=text.split(f'function {label}ConstantCache(T::Type, T2::Type)\n')[1].split('\nend\n')[0]
  body='\n'.join(line.split('#')[0] for line in body.splitlines())
  body=re.sub(r'BigInt\(\s*(-?\d+)\s*\)',r'\1',body)
  pat=r'^\s*([abc]\d+|btilde\d+)\s*=\s*convert\(T2?,\s*(-?\d+)\s*(?://\s*(\d+)\s*)?\)'
  data={}
  for k,x,d in re.findall(pat,body,re.M):
   assert k not in data;data[k]=Q(x)/(Q(d)if d else 1)
  def key(i,j):return f'a{i+1:02d}{j+1:02d}' if digs else f'a{i+1}{j+1}'
  get=lambda k:data.get(k,Q(0))
  for kind,S in [('high',s),('low',s+1)]:
   ring=Algebra([],[])
   A=tuple(tuple(ring.const(get(key(i,j)))for j in range(i))for i in range(S))
   b=tuple(ring.const(get('b'+str(i+1))+(get('btilde'+str(i+1))if kind=='low'else 0))for i in range(S))
   T=A,b;c=clocks(ring,T)
   # All listed internal nodes match, last 1/2 nodes at t=1.
   C=[Q(0)]+[data['c'+str(i)]for i in range(1,8 if s==9 else 11)]+[Q(1)]*(S-(8 if s==9 else 11))
   assert [a[0]for a in c]==C,(label,kind)
   order=p
   D,W=exact_weights(ring,T,p+1)
   nz=[sum(ring.scale(w,fac(t))!=ring.const(D**n)for w,t in zip(row,trees(n)))for n,row in enumerate(W,1)]
   order=next((i for i,k in enumerate(nz)if k),p+1)
   print(label,kind,'order',order,'nonzero',nz,flush=True)
   assert order==(p if kind=='high' else p-1)
   name=label if kind=='high'else label+'-embedded'
   out[name]=dict(order=order,family='Tanaka-Muramatsu-Yamashita'if p==7 else 'Tsitouras-Papakostas',**store(ring,T))
   # Embedded variants could be studied later, but not independent source families.
 return out
if __name__=='__main__':
 print('source SHA256',sha(sys.argv[1]))
 dump('sciml-exact-coefficients.json',extract(sys.argv[1]))
