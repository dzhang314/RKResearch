"""Replay inconclusive positive-coupling terminal-left boxes."""
import ast,sys,pathlib,runpy,itertools as it
from fractions import Fraction as F
import numpy as np
p=pathlib.Path(__file__).resolve().with_name('rk_negative_triple_corner.py')
m=runpy.run_path(str(p));g=m['g'];core=g['core']
def screen(box,ids):
 a,b,c,d=box
 corners=[core['roots'](t,k) for t,k in it.product((a,b),(c,d))]
 lo=np.minimum.reduce([v[0] for v in corners]);hi=np.maximum.reduce([v[1] for v in corners])
 en=(box,lo,hi)
 ids=m['literal_anchor_screen'](ids,en,c,d)
 return g['screen'](box,ids,lo,hi) if len(ids) else ids
if __name__=='__main__':
 f=pathlib.Path(sys.argv[1]);depth=int(sys.argv[2]) if len(sys.argv)>2 else 12;pairs=[]
 for line in f.read_text().splitlines():
  if not line.startswith('LEFT '):continue
  x,y=line[5:].split(') [',1);box=ast.literal_eval(x+')');roles=ast.literal_eval('['+y)
  q=tuple(F(float(np.nextafter(z,-np.inf if k%2==0 else np.inf))) for k,z in enumerate(box))
  q=(max(F(0),q[0]),q[1],max(F(0),q[2]),q[3])
  pairs.append((q,np.array([np.flatnonzero(np.all(g['alloc']==r,axis=1))[0] for r in roles]),0))
 total=unresolved=0;initial=len(pairs)
 while pairs:
  box,ids,d=pairs.pop();total+=1
  rr=screen(box,ids)
  if not len(rr):continue
  if d==depth:unresolved+=1;print('LEFT',tuple(map(float,box)),g['alloc'][rr].tolist(),flush=True);continue
  q=d%2*2;k=(box[q]+box[q+1])/2;A=list(box);B=list(box);A[q+1]=k;B[q]=k
  pairs.extend((tuple(v),rr,d+1) for v in (A,B))
 print('positive initial',initial,'boxes',total,'unresolved',unresolved,flush=True)
 sys.exit(bool(unresolved))
