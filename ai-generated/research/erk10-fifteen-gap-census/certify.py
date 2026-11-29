#!/usr/bin/env python3
"""Check explicit proposed simple seeds using the true unscaled chart and full p² physical decoder."""
import sys,json,time,math,itertools
from pathlib import Path
ap=sys.argv[1:]
if len(ap)!=3:raise SystemExit('usage: certify.py RESEARCH CANDIDATES OUTPUT.tsv')
root=Path(ap[0]).resolve();cand=Path(ap[1]);out=Path(ap[2])
src=(root/'erk10-fifteen-bounded-regular-lifts/regular.py').read_text()
sys.argv=['-','--research',str(root)]
rns={'__file__':str(root/'erk10-fifteen-bounded-regular-lifts/regular.py')};exec(compile(src[:src.index('if arg.find:')],'regular.py','exec'),rns)
start=time.perf_counter();n=nt=0;failed=[];rejected=0
with cand.open()as stream,out.open('w') as dst:
 for p,group in itertools.groupby((list(map(int,s.split()))for s in stream if s.strip() and not s.startswith('#')),key=lambda x:x[0]):
  rns['p']=p;got=False
  for row in group:
   nt+=1;s=row[:9]
   try:d=rns['verify_seed'](s)
   except (ValueError,ZeroDivisionError,AssertionError,rns['sp'].Reject):rejected+=1;continue
   b=d['bush_defect']%p;assert b and d['modulus']==p*p
   dst.write(' '.join(map(str,s+[b,d['bush_defect']]))+'\n');n+=1;got=True;break
  if not got:failed.append(p)
  if n and n%1000==0:print('passed',n,'through',p,'seconds',round(time.perf_counter()-start,1),flush=True)
print('verified',n,'attempted',nt,'rejected',rejected,'no valid in stream',failed,'seconds',round(time.perf_counter()-start,2),flush=True)
