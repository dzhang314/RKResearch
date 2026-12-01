from types import FunctionType
from contextlib import redirect_stdout
import io
from pathlib import Path
from collections import Counter
from math import prod
import json,sys
r=Path(__file__).resolve().parent.parent;base='sdirk-eight-silent-one-eight-reverse-live-affine-shared-quintic-hole7-arithmetic-';regular=r/(base+'regular-arith8-closed')
def ingress(lane,head,gate):
 src=r/(base+{'J':'j0-closed','D':'rank0-closed','R':'regular-arith8-closed'}[lane]);sys.path.insert(0,str(src));sys.path.append(str(regular))
 def hook(fn,name,f):
  ns=dict(fn.__globals__);ns[name]=f;return FunctionType(fn.__code__,ns,fn.__name__)
 with redirect_stdout(io.StringIO()):
  if lane=='J':
   import check_j0_seventh as q;fn=hook(q.complete_local,'fiber',head);ds,dt=fn(1),fn(2);assert sum(ds.values())==4 and sum(dt.values())==10
  elif lane=='D':
   import check_rank_0_seventh as q;hook(q.check,'fiber',head)()
  else:
   import check_arithmetic_seventh_closed as q;hook(q.check,'arith_rear',gate)()
