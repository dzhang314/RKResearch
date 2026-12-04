from etable import *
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

cs,w,f,h,aa,B6,B7,B8,EV,WV,illegal,piv=tableau()
assert all(0 not in q for q in piv) and all(0 not in z for z in illegal)
mv,lip,jac=cer
assert mv<A('6.257e-260') and lip<A('6.91e-221') and A('-7.843e-22')<jac<A('-7.842e-22')
assert abs(x10-A('.29158294'))<A('1e-8') and abs(x11+A('.44004516'))<A('1e-8')
assert min(abs(q-z).lower()for i,q in enumerate(allr)for z in allr[:i])>A('.02116')
assert sum(v>0 for v in w)==12 and sum(v<0 for v in w)==7 and sum(0 not in v*z for v,z in zip(w,f))==16
assert min(abs(v*z).lower()for v,z in zip(w,f)if 0 not in v*z)>A('2.599e-14')
nz(M([[EV[j][i]for j in(0,1)]for i in(9,10)]).det())
for z,d in [(B6,9),(B7,12),(B8,14)]:nz(M([v[:d]for v in z]).det())
for v,e in zip(EV,WV):zero([a-b for a,b in zip(av(aa,v),e)],'1e-110')
M3=hull0(mset);K5=divmod(T0,M3)[0];ka=K5(O)/nz(f20)
rx=[bw*(K5(t)-ka*z)for t,z,bw in zip(cs,f,w)]
for i in (0,5,13):
 p=divmod(M3,X-cs[i])[0];rx[i]-=(K5*p).integral()(O)/nz(M3.derivative()(cs[i]))
zero([dot(rx,v)for v in B8],'1e-110')
for q,z in zip(known,knownz):zero([F(q)-z*L(q),z*z+SS(q)*z-kg*T0(q)],'1e-150')
assert A('-1.175')<illegal[0]<A('-1.174') and A('-.799')<illegal[1]<A('-.798') and A('.381')<illegal[2]<A('.382')
pf=prof(aa);nt=0
for k in range(1,13):
 rs=[dot(w,pf(t))-O/fact(t)for t in trees(k)];zero(rs,'6.24e-198');nt+=len(rs)
assert nt==7813
bad=(((),(),()),((),(),(),(),(),(),()));val=dot(w,pf(bad))-O/fact(bad)
assert A('.00000262234')<val<A('.00000262235')
print('five-variable interval contraction for the tenth and eleventh stages, terminal positive quadratic branch and seven remaining simple marked roots')
print('physical stage ten in (.29158293,.29158295), stage eleven in (-.44004517,-.44004515); two independent prefix input triples at stages ten and eleven')
print('sixteen distinct marked sites; twelve positive and seven negative weights, gap >.02116, minimum individual |bf|>2.599e-14')
print('all three prescribed anchored primitives globally realized; ranks 9, 12, 14 at sizes six, seven, eight; the extra scalar-annihilating row kills the full size-eight space')
print('all 7813 original trees through twelve have absolute defect below 6.24e-198; a size-thirteen defect lies in (.00000262234,.00000262235)')
print('three noncausal entries in the next particular nine-row size-eight adjoint correction are all separated from zero')
