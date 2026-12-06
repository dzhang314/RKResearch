"""Extract literal mathematical coefficients from the archived public data source.

Only integer/rational expressions in one named radical are admitted; decimals
and unrestricted language expressions are intentionally rejected. No solver
implementation is incorporated.
"""
from pathlib import Path
from algebra import Algebra,store,clocks,exact_weights
from core import Q,sha,dump,trees,fac
import re,sys

def one(body,key,p,s,radical,family,low=0):
 ring=Algebra(['x']if radical else [],[[radical]]if radical else [])
 P=re.compile(r'^\s*(A|c|α|αEEst)\[(\d+)(?:,\s*(\d+))?\]\s*=\s*(.*?)\n(?=\s*(?:(?:A|c|α|αEEst)\[|\w+ = map\(|return))',re.M|re.S)
 # Avoid greedy newline match swallowing consecutive assignments; the
 # source uses one assignment per physical line, optionally continued.
 lines=body.splitlines()
 ds={}
 for i,line in enumerate(lines):
  m=re.match(r'\s*(A|c|α|αEEst)\[(\d+)(?:,\s*(\d+))?\]\s*=\s*(.*)',line)
  if not m:continue
  a,b,c,expr=m.groups()
  j=i+1
  while j<len(lines) and lines[j].strip() and not re.match(r'\s*(?:A|c|α|αEEst)\[\d+',lines[j]) and not re.match(r'\s*(?:A|c|α|αEEst)\s*=\s*map',lines[j]):
   expr+=' '+lines[j].strip();j+=1
  expr=expr.split('#')[0]
  expr=re.sub(r'BigInt\(\s*(-?\d+)\s*\)',r'\1',expr).replace('//','/')
  if radical:expr=re.sub(rf'{radical}\s*\^\s*\(\s*1\s*/\s*2\s*\)','x',expr)
  k=(a,int(b)-1,None if c is None else int(c)-1)
  assert k not in ds
  try:ds[k]=ring.expr(expr.strip())
  except Exception as e:raise ValueError((key,k,expr))from e
 A=tuple(tuple(ds.get(('A',i,j),ring.zero)for j in range(i))for i in range(s))
 c=tuple(ds.get(('c',i,None),ring.zero)for i in range(s))
 out={}
 for n,P,label in [('α',p,key),('αEEst',low,key+'-embedded')]:
  if not P:continue
  b=tuple(ds.get((n,i,None),ring.zero)for i in range(s))
  # Remove trailing stages unused by output; no removal of interior chronology.
  m=max(i for i,x in enumerate(b)if any(x))+1
  T=A[:m],b[:m]
  assert clocks(ring,T)==c[:m],(label,'row sum')
  D,W=exact_weights(ring,T,P+1)
  nz=[sum(ring.scale(w,fac(t))!=ring.const(D**n)for w,t in zip(row,trees(n)))for n,row in enumerate(W,1)]
  actual=next((i for i,k in enumerate(nz)if k),P+1)
  print(label,'actual',actual,'advertised',P,'stages',m,'nonzero',nz,flush=True)
  assert actual==P,(label,actual)
  out[label]=dict(order=P,family=family,**store(ring,T))
 return out

METHODS=[
 ('Lawson6',6,7,51,'Lawson',0),
 ('Huta6',6,8,0,'Huta',0),
 ('Huta62',6,8,0,'Huta',0),
 ('TsitourasPapakostas6',6,8,0,'Tsitouras-Papakostas',0),
 ('TanakaKasugaYamashitaYazaki6A',6,9,0,'Tanaka-Muramatsu-Yamashita',0),
 ('Curtis8',8,11,21,'Curtis',0),
 ('Sharp9',9,16,6,'Sharp',8),
 ('Tsitouras9',9,16,6,'Tsitouras-Papakostas',8),
]
if __name__=='__main__':
 source=Path(sys.argv[1]);s=source.read_text();print('source hash',sha(source));R={};F={}
 for args in METHODS:
  k=args[0]
  try:R.update(one(s.split('function construct'+k+'(')[1].split('\nend\n')[0],*args))
  except Exception as e:print('FAILED',k,type(e).__name__,str(e)[:500],flush=True);F[k]=str(e)
 dump('devtools-exact-coefficients.json',R);dump('devtools-reconstruction-exclusions.json',F)
