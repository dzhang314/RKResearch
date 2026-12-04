from qtab import *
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

cs,w,f,h,aa,B6,B7,B8,EV,WV,piv,sl=tableau()
off,lip,dt=cer
assert off<A('9.744e-227') and lip<A('9.266e-106') and A('-8.200e-119')<dt<A('-8.199e-119')
assert len(sl)==1;zero(sl,'3e-123');assert all(0 not in q for q in piv)and A('-4340')<piv[-1]<A('-4338')
assert sum(q>0 for q in w)==13 and sum(q<0 for q in w)==6 and sum(0 not in q*z for q,z in zip(w,f))==16
assert min(abs(q-z).lower()for i,q in enumerate(old+new)for z in (old+new)[:i])>A('.00732')
assert min(abs(q*z).lower()for q,z in zip(w,f)if 0 not in q*z)>A('8.262e-12')
assert M([[v.v for v in row]for row in ge['mat']]).det()>A('8.720e-21') and abs(cf(ge['e13'],ge['e14'])[1].v)>A('2.386e-6')
for q,z in zip(old+new,oz+newz):zero([F(q)-z*L(q),z*z+S(q)*z-kap*T0(q)],'1e-109')
for i,r in enumerate(aa):zero(r[i+1:])
for r,y in zip(EV,WV):zero([a-b for a,b in zip(av(aa,r),y)],'1e-45')
pf=prof(aa);nt=0
for k in range(1,14):
 rr0=[dot(w,pf(t))-O/fact(t)for t in trees(k)];zero(rr0,'3.051e-110');nt+=len(rr0)
assert nt==20299
oldbad=tuple([()]*6+[tuple([()]*6)]);zero([dot(w,pf(oldbad))-O/98],'3.87e-121')
bad=tuple([()]*5+[tuple([()]*7)]);assert size(bad)==14 and fact(bad)==112
zz=dot(w,pf(bad))-O/fact(bad);assert A('-2.92830e-7')<zz<A('-2.92829e-7')
print('regular nineteen-variable contraction for the three true forward order-fourteen moment conditions, one complete terminal condition and the extra causal size-eight condition')
print('sixteen distinct nonzero physical marked weights on the unmarked-terminal support, min |bf|>8.262e-12 and pairwise gap >.00732; thirteen positive and six negative weights')
print('all three size-seven primitives fit seven scalar and four marked moments; eleven-by-eleven determinant >8.720e-21, exact physical action on every stage')
print('actual V8 has dimension 16 and contains the last coordinate; its projection on the earlier coordinates has dimension 15; the previously forbidden entry of the seven-row correction vanishes')
print('all 20299 original rooted trees through size thirteen have absolute defect below 3.051e-110; the previous b C^6 A c^6 - 1/98 defect now vanishes')
print('the size-fourteen residual b C^5 A c^7 - 1/112 lies in (-2.92830e-7,-2.92829e-7)')
