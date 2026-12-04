from tableau import *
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
cs,w,f,h,aa,B6,B7,piv=tableau()
assert G.degree()==16 and F.degree()==7 and L.degree()==4
gap=min(abs(t-z).lower()for i,t in enumerate(allr)for z in allr[:i])
assert gap>A('.0295') and len(allr)==16
for t,z in zip(known,knownz):zero([F(t)-z*L(t),z*z+SS(t)*z-kg*T0(t)])
assert sum(0 not in x for x in w)==19 and sum(x>0 for x in w)==13 and sum(x<0 for x in w)==6
assert sum(0 not in v*z for v,z in zip(w,f))==16 and min(abs(b*z).lower()for b,z in zip(w,f)if 0 not in b*z)>A('7.61e-13')
assert sum(0 not in z for z in h)==1 and 0 not in w[3]and 0 not in f[3]and 0 not in BB[1][3]
assert 0 not in M([z[:9]for z in B6]).det() and 0 not in M([z[:12]for z in B7]).det()
print('16 distinct real marked abscissae, gap >.0295, min individual |b_i*f_i| >7.61e-13; 13 positive and 6 negative weights')
print('one supported h, previously hidden fourth stage weighted; exact through-six rank 9 and through-seven rank 12 with new c^3*f')
print('scalar powers through 13; f powers of the clock through 10, f^2 through 7, f^3 through 2; three complete scalar adjoints and the stated two marked-polynomial full rows')
pf=prof(aa);nn=0;upper=Z
for n in range(1,13):
 vs=[dot(w,pf(t))-O/fact(t)for t in trees(n)];zero(vs,'1.8e-205');upper=max(upper,mx(vs));nn+=len(vs)
assert nn==7813
bad=(((),(),()),((),(),(),(),(),(),()));er=dot(w,pf(bad))-O/fact(bad);assert size(bad)==13 and A('-.008562')<er<A('-.008561')
print('all 7813 original trees through twelve, max absolute enclosure <1.8e-205; size-thirteen residual in (-.008562,-.008561)')
