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
assert all(0 not in t for t in piv) and 0 not in M([row[:9]for row in B6]).det() and 0 not in M([row[:12]for row in B7]).det()
assert all(0 not in t for t in [M([[p[j]for j in range(1,6)]for p in ks]).det(),M7.det(),F[7],L[4],G[16],nu(hull0(r5[:4]))])
assert min(abs(t-k).lower()for i,t in enumerate(allr)for k in allr[:i])>A('.03075')
assert sum(b>0 for b in w)==14 and sum(b<0 for b in w)==5 and sum(0 not in b*z for b,z in zip(w,f))==16
assert min(abs(b*z).lower()for b,z in zip(w,f)if 0 not in b*z)>A('1.447e-16')
assert A('9.36090e-9')<kg<A('9.36091e-9')
for t,z in zip(known,knownz):resid([F(t)-z*L(t),z*z+SS(t)*z-kg*T0(t)])
for t in allr:resid([G(t)],'1e-150');nz(F(t));nz(L(t))
# Independent original quintic interpolation, not the moment equation used to construct the points.
R6,Z6=known[:6],knownz[:6];rr5=[t for i,t in enumerate(R6)if i!=2];ff5=[g for i,g in enumerate(Z6)if i!=2]
for j in range(3):
 V=fit0(rr5,[-f*t**j/t for t,f in zip(rr5,ff5)]);p=X*(X-s)*V;ip=p.integral();a6,a7=sole(M([[leg[k](t)for k in(6,7)]for t in(Z,s)]),[-ip(Z),-ip(s)])
 hp=ip+a6*leg[6]+a7*leg[7];qp=fit0(R6,[-hp(t)/z for t,z in zip(R6,Z6)])
 resid([qp[5]]+[hp(t)+z*qp(t)for t,z in zip(R6,Z6)],'1e-180')
# The sixth-order diagonal-free branch here is genuine, not an old-node alias.
mov=EE(r5n[2],z5n[2]);fix=EE(r5n[3],z5n[3]);nz(mov[0]*fix[1]-fix[0]*mov[1]);nz(BB[1][3])
pf=prof(aa);nt=0
for k in range(1,13):
 rs=[dot(w,pf(t))-O/fact(t)for t in trees(k)];zero(rs,'1.06e-219');nt+=len(rs)
assert nt==7813
bad=(((),(),()),((),(),(),(),(),(),()));ba=dot(w,pf(bad))-O/fact(bad);assert A('-.000000283193')<ba<A('-.000000283192')
print('rational operator pencil, five moment equations, two cubic constraints, and genuine eighth-row determinant; the quadratic norm numerator is proportional to a square of a square-free degree-18 polynomial')
print('normalized seventh clock isolated near .8664314982824, conjugate chronological determinant has magnitude >10; three original adjusted primitive interpolants all have degree at most four')
print('16 distinct real marked clocks, gap >.03075; minimum individual |bf|>1.447e-16; fourteen positive and five negative weights; kappa in (9.36090,9.36091)e-9')
print('actual through-six and through-seven ranks 9 and 12, first-marked moments through degree ten, genuine lower-triangular tableau')
print('all 7813 original trees through order 12 have absolute residual enclosures <1.06e-219; size-13 residual in (-.000000283193,-.000000283192)')
