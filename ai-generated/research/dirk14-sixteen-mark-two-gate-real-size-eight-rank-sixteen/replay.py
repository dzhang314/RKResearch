from realization import *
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

cs,w,f,h,aa,B6,B7,B8,W,piv,ix=tableau()

assert G.degree()==16 and F.degree()==7 and L.degree()==4
assert len(rr)==9 and len(allr)==16 and min(abs(t-u).lower()for i,t in enumerate(allr)for u in allr[:i])>A('.024')
assert sum(v>0 for v in w)==13 and sum(v<0 for v in w)==6 and sum(0 not in x*y for x,y in zip(w,f))==16
assert min(abs(b*z).lower()for b,z in zip(w,f)if 0 not in b*z)>A('7.76e-16')
for t,z in zip(known,knownz):zero([F(t)-z*L(t),z*z+SS(t)*z-kg*T0(t)])
for t in allr:zero([G(t)]);nz(F(t));nz(L(t))
assert all(0 not in v for v in piv)and all(0 not in M([z[:n]for z in B]).det()for n,B in [(9,B6),(12,B7),(16,B8)])
assert A('.00187180')<kg<A('.00187182')and A('5024.46')<level<A('5024.47')
ranges=[('-746419','-746417'),('-28395','-28394'),('505508','505510'),('.007267','.007269'),('.20822','.20823'),('.01439','.01441')]
for z,(a,b) in zip(ix,ranges):assert A(a)<z<A(b)
pf=prof(aa);nall=0;ma=Z
for n in range(1,13):
 residual=[dot(w,pf(t))-O/fact(t)for t in trees(n)];zero(residual,'2.41e-53');nall+=len(residual)
assert nall==7813
bad=(((),(),()),((),(),(),(),(),(),()));br=dot(w,pf(bad))-O/fact(bad);assert size(bad)==13 and A('.0000283101')<br<A('.0000283102')
print('11-component true zero: displacement <7.33e-241, contraction <8.71e-69 on radius 1e-110, center Jacobian determinant in (1.94,1.95)e-16')
print('kappa in (.00187180,.00187182), leading L in (5024.46,5024.47), 16 distinct nonzero marks, gap >.024, individual |bf|>7.76e-16; weights 13 positive, 6 negative')
print('actual V6,V7,V8 ranks 9,12,16; ten forward moment requirements on three extensions, d3 and marked first adjoint are quadratic marked rows; terminal four-site gate exact')
print('all 7813 original conditions through 12: absolute enclosures <2.41e-53; explicit size-13 residual in (.0000283101,.0000283102)')
print('six nonzero forbidden entries remain in the advertised eight-row fresh-column correction; not an order-13 or order-14 tableau')
