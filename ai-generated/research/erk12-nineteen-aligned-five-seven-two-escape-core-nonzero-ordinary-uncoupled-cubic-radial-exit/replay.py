#!/usr/bin/env python3
# Independent clean-origin tenth guard using the original pinned paired donor rows.
from hashlib import sha256
from pathlib import Path
import sys

p=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parent.parent/'erk12-nineteen-aligned-five-seven-two-escape-core-complementary-coupled-radial-origin-root-complete'/'replay.py'
data=p.read_bytes()
assert sha256(data).hexdigest()=='4055f70d98a14ddc68fe40466652700ab8ec399e960a4669a13c55d1099cdea4'
src=data.decode()
key='  for raw in (False,True):\n'
assert src.count(key)==1
inject='''  # At a clean numerical origin only the genuine three grade-six rows are used.
  assert all(dot(FF[j],gg(F(0),F(0)))-sc(j,F(0))-LL[j](0)*Wb(F(0),F(0))==0 for j in range(3))
  mm=[extra[0][i](0)*extra[1][j](0)-extra[0][j](0)*extra[1][i](0)for i,j in combinations(range(3),2)]
  assert all(v!=0 for v in mm)
  checked_origin.append(f.degree())
'''
state={'checked_origin':[]}
exec(compile(src.replace(key,inject+key,1),'pinned-radial-origin-guard','exec'),state)
assert sorted(state['checked_origin'])==[14,54]
print('Clean origin tenth: all 68 slots give three nonzero added-column minors in the genuine sixth-grade rows.',flush=True)
