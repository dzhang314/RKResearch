"""Parallel exact cover of the negative projective chart.

Each of the 512 cells at fixed depth nine is examined independently.
The partition covers the original rectangle; every leaf at depth 30
has exactly the original dimensions. Filtering above depth nine is
not assumed: each cell starts with every allocation. Local checkpoint
files are resumable progress artifacts, not proof certificates.
"""
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
from pathlib import Path
import hashlib,json,os,runpy,sys
import numpy as np
B=Path(__file__).resolve().parent
# Import the actual terminal-left screen: the generic outer screen
# has different allocations and would certify a different chart.
# Intercept only the final DFS call, preserving the target runner's
# injected globals and the complete exact screen.
original_run_path=runpy.run_path
captured={}
def intercept(path,*args,**kwargs):
 result=original_run_path(path,*args,**kwargs)
 if Path(path).name=='check-dirk14-outer-projective.py':
  g=result['run'].__globals__
  exec("def stop_before_dfs(depth,region): return False",g)
  result['run']=g['stop_before_dfs']
  captured['globals']=g
 return result
argv=sys.argv[:]
try:
 sys.argv=[str(B/'check-dirk14-pure-forward-terminal-left-rank.py'),'negative','30']
 runpy.run_path=intercept
 try:original_run_path(sys.argv[0])
 except SystemExit as e:assert not e.code
finally:
 runpy.run_path=original_run_path
 sys.argv=argv
g=captured['globals']
screen,alloc=g['screen'],g['alloc']
assert screen.__name__=='sc' and len(alloc)==1260

# Include all actual source dependencies used by the original checkpoint.
files=sorted(set(B.glob('check-dirk14-*.py'))|set(B.glob('check-jacobi-*.py'))|
             {B/'rk_interval_checkpoint.py',Path(__file__).resolve()})
h=hashlib.sha256()
for p in files:h.update(p.name.encode());h.update(hashlib.sha256(p.read_bytes()).digest())
fingerprint=h.hexdigest()
def split(box,d):
 a,b,c,e=box
 if d%2==0:
  m=(a+b)/2;return [(a,m,c,e),(m,b,c,e)]
 m=(c+e)/2;return [(a,b,c,m),(a,b,m,e)]
def roots():
 boxes=[(F(0),F(1),F(0),F(7,6))]
 for d in range(9):boxes=[q for b in boxes for q in split(b,d)]
 assert len(boxes)==512
 return boxes
def work(arg):
 n,box,path=arg
 p=Path(path)/f'part-{n:03d}.json'
 stack=[(box,np.arange(len(alloc)),9)];total=unresolved=left=0
 if p.exists():
  obj=json.loads(p.read_text());assert obj['fingerprint']==fingerprint
  total,unresolved,left=obj['counts']
  stack=[(tuple(map(F,b)),np.array(i,dtype=int),d) for b,i,d in obj['stack']]
 def save():
  obj=dict(fingerprint=fingerprint,counts=[total,unresolved,left],
      stack=[(list(map(str,b)),i.tolist(),d) for b,i,d in stack])
  t=p.with_suffix('.tmp');t.write_text(json.dumps(obj,separators=(',',':')));t.replace(p)
 while stack:
  if total%128==0:save()
  b,ids,d=stack.pop();total+=1
  if b[0]>b[3]:continue
  rest=screen(b,ids,True)
  if not len(rest):continue
  if d==30:
   unresolved+=1;left+=len(rest)
   with (Path(path)/f'part-{n:03d}.left').open('a') as f:print('LEFT',tuple(map(str,b)),alloc[rest].tolist(),file=f)
   continue
  stack.extend((q,rest,d+1) for q in split(b,d))
 save()
 return n,total,unresolved,left
if __name__=='__main__':
 path=Path(sys.argv[1]);path.mkdir(parents=True,exist_ok=True)
 with ProcessPoolExecutor(max_workers=int(sys.argv[2]) if len(sys.argv)>2 else 8) as pool:
  for result in pool.map(work,[(i,b,str(path)) for i,b in enumerate(roots())]):print(result,flush=True)
