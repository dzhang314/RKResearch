from paths import src
from types import FunctionType
from contextlib import redirect_stdout
from io import StringIO
import sys
def head(tail,cache=None):
 sys.path.insert(0,src('arithmetic-ordinary-arith8-closed'))
 import check_arithmetic8_closed as q
 rows=[]
 def bridge(K,W,g,r,s,y,cs):
  X=W.gen();a,b=2+2*K(285),3+4*K(285)
  H=W(cs);assert H.degree()==4
  with redirect_stdout(StringIO()):ans=tail('arithmetic',K,W,g,r,H,(X-g*a)*(X-g*b),(X-g*s)*(X-g*y))
  rows.append((K.degree(),H(r)!=0,ans));return 1
 local=FunctionType(q.local.__code__,dict(q.local.__globals__,late=bridge))
 with redirect_stdout(StringIO()):
  if cache:R=q.cached(cache)
  else:
   _,R,_,dig=q.exact_head();assert dig==q.cached.__globals__['EXPECTED_FINGERPRINT']
  N,U=q.check_locator(R);local(R,N,U)
 assert [q[0] for q in rows]==[1,1,1,2,2,3,243,282] and all(q[1] for q in rows)
 print('exact arithmetic head scalar fingerprint 6f98464b9fd52d531c28306c4bdd2604005daaca37ad926dc25847420ee7ba60: original 4396, paid 3721, locator 12 squared and complement 3697; local 559=24+535, leading units in degrees 30,2,1',flush=True)
 return rows
