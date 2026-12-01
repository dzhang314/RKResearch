"""Original homogeneous five-slot cuts. Input g,u specialize OR remain exact ring variables."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from itertools import product
from math import factorial
from functools import lru_cache
R=Path(__file__).resolve().parent;old=SourceFileLoader('wm',str(R.parent/'sdirk-eight-ten-stage-depth-seven-finite-real-diagonals/word_matrix.py')).load_module()
q=SourceFileLoader('q',str(R.parent/'sdirk-eight-depth-eight-two-ended-accelerated-quadratics/model.py')).load_module()
def theta(k,g,u):
 S=[j for j in range(3,8) if j!=k];one=old.one;zero=old.zero
 @lru_cache(None)
 def word(w):return sum(((40320//factorial(i+1))*x for i,x in enumerate(q.spin(q.head(g,u),w,g))),zero)
 def moments(marks):
  d={}
  for bits in product((0,1),repeat=len(marks)):
   w=list('NNNNN');m=0
   for (slot,j),b in zip(marks,bits):
    assert w[slot]=='N';w[slot]='I' if b else 'C'
    if b:m|=1<<j
   d[m]=(-1)**sum(bits)*word(''.join(w))
  return d
 def cov(l,r):
  l=[(S[i]-3,i) for i in l];r=[(S[i]-4,i) for i in r];m=moments(l+r);n=old.prod(moments(l),moments(r))
  return {k:word('NNNNN')*y-n[k] for k,y in m.items()}
 a=([zero,one],[one,zero]);c=old.mov(cov([0],[2]),0,2,a);d=old.mov(cov([0],[3]),0,3,a);b=old.mov(cov([1],[3]),3,1,d);A=[a,b,c,d]
 return old.R3(old.apply(cov([0],[2,3]),A,[0,2,3]),old.apply(cov([0,1],[3]),A,[0,1,3]))
