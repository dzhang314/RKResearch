#!/usr/bin/env python3
from itertools import permutations
from pathlib import Path
from collections import Counter
import runpy,json
O=runpy.run_path(str(Path(__file__).parent.parent / 'dirk12-two-copy-eleven-scalar-control' / 'construct-F13.py'))
shapes=((0,((3,4,5,7,9,12),(2,10,11))), (1,((3,5,7,8,10,11),(4,6,9))))
count=Counter()
sol=[]
for index,(C,H) in shapes:
  W=tuple(sorted((0,1,*C,*H)))
  for z,u in permutations(C,2):
    for a in range(1,13):
      try:K=O['stem'](a,z,u)
      except ValueError:continue
      if K is None:continue
      A,c,P,L,F=K
      count[index,'banks']+=1
      for s in permutations(tuple(x for x in C if x not in (z,u))):
        count[index,'regular chronologies']+=1
        try:R=O['fit'](W,C,H,s,z,u,K)
        except ValueError:continue
        if R is None:continue
        sol.append((a,z,u,*s,index))
        count[index,'top/merge success']+=1
for k,v in sorted(count.items()):print(k,v)
print('a coeffs',sorted(set(r[0] for r in sol)))
print('distinct a,z,u,one late',len({(a,z,u,min(c,d),i) for a,z,u,g,k,c,d,i in sol}))
Path('full-regular13.json').write_text(json.dumps(sol,separators=(',',':'))+'\n')
