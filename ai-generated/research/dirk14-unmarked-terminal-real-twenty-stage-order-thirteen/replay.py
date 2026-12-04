from utable import *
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

cs,w,f,h,aa,B6,B7,B8,EV,WV,piv=tableau()
nz(BB[1][3]);nz(BB[2][3]);nz(F[7]);nz(L[4]);nz(G[16])
mv,lip,det=cer
assert mv<A('1.03e-242') and lip<A('2.019e-154') and A('-7.949e-63')<det<A('-7.947e-63')
assert all(0 not in z for z in piv)and A('37.3991')<piv[-1]<A('37.3992')
assert sum(z>0 for z in w)==14 and sum(z<0 for z in w)==5 and sum(0 not in z*t for z,t in zip(w,f))==16
assert min(abs(t-k).lower()for i,t in enumerate(allr)for k in allr[:i])>A('.02459')
assert min(abs(z*t).lower()for z,t in zip(w,f)if 0 not in z*t)>A('5.248e-13')
assert cs[-1]==1 and f[-1]==0 and A('.02067')<w[-1]<A('.02068')
for q,z in zip(known+fresh8,knownz+[a.v for a in gg.fresh]):zero([F(q)-z*L(q),z*z+SS(q)*z-kg*T0(q)],'1e-100')
for b,n in ((B6,9),(B7,12),(B8,14)):nz(M([v[:n]for v in b]).det())
for e,p in zip(EV,WV):zero([a-b for a,b in zip(av(aa,e),p)],'1e-75')
for i,row in enumerate(aa):zero(row[i+1:])
pf=prof(aa);nt=0
for k in range(1,14):
 rr0=[dot(w,pf(t))-O/fact(t)for t in trees(k)];zero(rr0,'1.037e-137');nt+=len(rr0)
assert nt==20299
bad=tuple([()]*6+[tuple([()]*6)]);assert size(bad)==14 and fact(bad)==98
res=dot(w,pf(bad))-O/fact(bad);assert A('-3.23478e-8')<res<A('-3.23477e-8')
print('validated fourteen-variable real root, displacement <1.03e-242 and derivative norm <2.019e-154 on the radius-1e-185 box')
print('three unmarked measured sites 0,s,1, with the unmarked terminal at 1; sixteen individually nonzero marked weights; fourteen positive weights, five negative and one zero')
print('all three physical primitive stages through size eight; dim V6=9, dim V7=12, dim V8=14')
print('five complete terminal adjoints d0=d1=0, d2=gamma times ell, and d3 and ell A in span(ell,ell Y); d4 and ell Y A kill V8; d5 and ell Y^2 A kill V7')
print('all 20299 original rooted trees through size thirteen have absolute defect below 1.037e-137; the size-fourteen defect b C^6 A c^6 - 1/98 lies in (-3.23478e-8,-3.23477e-8)')
