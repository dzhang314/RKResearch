"""Read the literal coordinates, without the donor construction or quotient gates.
Enumerate unnormalized elementary differentials by leaf grafting."""
from pathlib import Path
from functools import lru_cache
from math import factorial,prod
import sys,json
root=Path(__file__).resolve().parent;sys.path.insert(0,str(root.parent/'erk11-seventeen-fixed-ancestry'))
from exact import Z,O,rat,add,neg,mul,norm
p=json.loads((root/'literal.json').read_text());assert p['through']==8 and p['positive_radicals']
def K(v):
 assert len(v)==9 and v[-1]>0;return norm(v[:8],v[-1])
def L(v):return tuple(map(K,v))+tuple([Z]*(6-len(v)))
c=list(map(K,p['modulus_ascending']));assert len(c)==7 and c[-1]==O
z=(Z,)*6;one=(O,)+(Z,)*5
def la(a,b):return tuple(add(x,y)for x,y in zip(a,b))
def lm(a,b):
 r=[Z]*11
 for i,x in enumerate(a):
  for j,y in enumerate(b):r[i+j]=add(r[i+j],mul(x,y))
 for h in range(10,5,-1):
  v=neg(r[h])
  for j in range(6):r[h-6+j]=add(r[h-6+j],mul(v,c[j]))
 return tuple(r[:6])
def dot(a,b):
 r=z
 for x,y in zip(a,b):r=la(r,lm(x,y))
 return r
def sign(a):
 n,d=a
 if a==Z:return 0
 if not any(n[1:]):return 1 if n[0]>0 else -1
 k=4 if any(n[4:])else 2 if any(n[2:])else 1
 lo=norm([x if i<k else 0 for i,x in enumerate(n)],d);hi=norm([n[i+k]if i<k else 0 for i in range(8)],d)
 x,y=sign(lo),sign(hi)
 if not x or x==y:return y
 return x*sign(mul(a,(tuple(-v if i&k else v for i,v in enumerate(n)),d)))
def ev(x):
 v=Z
 for a in reversed(c):v=add(mul(x,v),a)
 return sign(v)
for i,j in p['root_isolators_1000']:assert ev(rat(i,1000))*ev(rat(j,1000))==-1
A=[[L(v)for v in row]for row in p['A']];w=list(map(L,p['w']));assert len(w)==len(A)==14 and all(len(row)<=i for i,row in enumerate(A))
@lru_cache(None)
def graft(t):
 sol={tuple(sorted(t+((),)))}
 for i,h in enumerate(t):
  for q in graft(h):sol.add(tuple(sorted(t[:i]+(q,)+t[i+1:])))
 return frozenset(sol)
@lru_cache(None)
def size(t):return 1+sum(map(size,t))
@lru_cache(None)
def gamma(t):return size(t)*prod(map(gamma,t))
@lru_cache(None)
def v(t):
 x=[one]*14
 for s in t:x=[lm(i,j)for i,j in zip(x,a(s))]
 return x
@lru_cache(None)
def a(t):return [dot(row,v(t))for row in A]
ts={()};cnt=0
for n,expected in enumerate([1,1,2,4,9,20,48,115],1):
 assert len(ts)==expected
 for t in ts:
  assert dot(w,v(t))==(rat(factorial(n),gamma(t)*factorial(n+3)),)+(Z,)*5;cnt+=1
 ts=set().union(*(graft(t)for t in ts)) if n<8 else set()
assert cnt==200
print('Independent literal leaf-grafting: 14 strict rows, six disjoint real branches, 200 unnormalized third-Beta equations verified.')
