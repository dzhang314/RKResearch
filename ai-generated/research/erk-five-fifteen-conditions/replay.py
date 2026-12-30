from fractions import Fraction as Q
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"erk-accuracy-hilbert-tree-envelope"))
from tree_norm import tree_data,defects
from family import construct

T,fac,_,_=tree_data(5)
tall=(((((),),),),)
mixed=((),(((),),))
assert fac[tall]==120 and fac[mixed]==30
count=0
for q in range(3,12):
 for p in range(-1,q):
  a=Q(p,q)
  try: r=construct(a)
  except ZeroDivisionError: continue
  if r is None:continue
  A,b=r
  for n in range(1,6):
   small={r:T[r] for r in range(1,n+1)}
   delta=defects([row[:i]for i,row in enumerate(A)],b,small,fac,Q)
   for t,d in delta.items():
    expected=(2-5*a)/120 if t==tall else (5*a-2)/120 if t==mixed else 0
    assert d==expected,(a,t,d,expected)
  count+=1
assert count>40
print("Exact family replays:",count,"all seventeen conditions verified with specified exceptions")
