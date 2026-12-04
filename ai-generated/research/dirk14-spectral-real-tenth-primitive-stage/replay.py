from tentable import *
from functools import lru_cache
@lru_cache(None)
def trees(n):
 if n==1:return ((),)
 sm=[(s,t)for s in range(1,n)for t in trees(s)]
 def sub(k,st):
  if not k:yield ();return
  for i in range(st,len(sm)):
   j,t=sm[i]
   if j>k:break
   for v in sub(k-j,i):yield (t,)+v
 return tuple(sub(n-1,0))
def size(t):return 1+sum(size(a)for a in t)
def fact(t):return size(t)*prod(fact(a)for a in t)
def prof(A):
 @lru_cache(None)
 def ea(t):return av(A,pf(t))
 @lru_cache(None)
 def pf(t):
  if not t:return [O]*len(A)
  out=ea(t[0])
  for a in t[1:]:out=[x*y for x,y in zip(out,ea(a))]
  return out
 return pf


cs,w,f,h,aa,B6,B7,EV,WV,piv=tableau()
assert all(0 not in z for z in piv) and abs(J.det())>A('9.588e-9') and off<A('1.37e-408') and lip<A('7.21e-230')
assert abs(x10-A('.288442363966565'))<A('1e-14')and abs(f10+A('.0004768081187485'))<A('1e-16')
assert min(abs(q-z).lower()for i,q in enumerate(allr)for z in allr[:i])>A('.03314')
assert sum(v>0 for v in w)==14 and sum(v<0 for v in w)==5 and sum(0 not in v*z for v,z in zip(w,f))==16
assert min(abs(v*z).lower()for v,z in zip(w,f)if 0 not in v*z)>A('5.031e-13')
for e,wi in zip(EV,WV):zero([dot(aa[9],e)-wi[9]],'1e-125')
nz(aa[9][9]);nz(EV[0][9]);nz(M([z[:9]for z in B6]).det());nz(M([z[:12]for z in B7]).det())
for q,z in zip(known,knownz):ze([F(q)-z*L(q),z*z+SS(q)*z-kg*T0(q)],'1e-150')
sep=[]
for j in range(10,19):sep.append(abs(M([[x[9]for x in EV],[x[j]for x in EV],[v[j]for v in WV]]).det()).lower())
assert min(sep)>A('2.23e-16')
pf=prof(aa);nt=0
for k in range(1,13):
 rs=[dot(w,pf(t))-O/fact(t)for t in trees(k)];zero(rs,'2.42e-185');nt+=len(rs)
assert nt==7813
bad=(((),(),()),((),(),(),(),(),(),()));value=dot(w,pf(bad))-O/fact(bad);assert A('.00000196854')<value<A('.00000196856')
print('exact rational-function identity of the seventh to eighth chronological branch at fixed beta; three-dimensional validated extra-stage zero')
print('physical tenth clock in (.28844236,.28844237), mark in (-.000476809,-.000476807); all three original anchored primitive values realized in its actual physical row')
print('sixteen distinct marked clocks with gap >.03314, min individual |bf|>5.031e-13, fourteen positive and five negative weights')
print('all 7813 original trees through twelve, max absolute enclosure <2.42e-185; a size-thirteen residual is in (.00000196854,.00000196856)')
print('none of the nine remaining preterminal sites can be placed at stage eleven for all three anchored primitives on this fixed scalar completion')
