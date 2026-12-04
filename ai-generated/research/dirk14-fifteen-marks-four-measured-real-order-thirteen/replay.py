from tableau15 import *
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

c,w,f,h,aa,b6,b7,b8,es,ws,piv,sl=tableau()
assert len(roughcl)==15 and len(c)==20 and sum(v>0 for v in w)==14 and sum(v<0 for v in w)==5
assert min(abs(v-t)for j,v in enumerate(roughcl)for t in roughcl[:j])>A('.00809')
assert min(abs(a*z)for a,z in zip(w,f)if 0 not in a*z)>A('1.427e-12')
assert abs(M([v[:12]for v in b7]).det())>A('3.33e-30') and abs(M([[v[i]for i in list(range(15))+[19]]for v in b8]).det())>A('2.47e-46')
for j in (1,2):nz(BB[j][3])
for n,lim in ((0,13),(1,11),(2,7),(3,3)):
 for j in range(lim+1):
  zero([sum((a*z**n*t**j for a,z,t in zip(w,f,c)),Z)-(O/(j+1)if n==0 else Z)],'1e-53')
for ww,ip in zip(ws,intp):
 for j in range(7):zero([sum((a*t**j*v for a,t,v in zip(w,c,ww)),Z)-(ip*X**j).integral()(O)],'1e-55')
 for j in range(4):zero([sum((a*z*t**j*v for a,t,z,v in zip(w,c,f,ww)),Z)],'1e-55')
pf=prof(aa);count=0;bound=Z
for j in range(1,14):
 rr=[dot(w,pf(t))-O/fact(t)for t in trees(j)];count+=len(rr)
 assert all(0 in z for z in rr)
 bound=max(bound,mx(rr))
assert count==20299 and bound<A('6.82e-29')
bad=tuple([()]*5+[tuple([()]*7)])
dv=dot(w,pf(bad))-O/fact(bad);assert fact(bad)==112 and A('3.35591e-9')<dv<A('3.35592e-9')
print('fifteen distinct weighted marks and four measured sites; fourteen positive weights and five negative, one zero; rough separation >0.00809')
print('exact scalar degrees 0..13, marked powers one/two/three through 11/7/3; all seven scalar and four marked primitive requirements on the three missing size-seven inputs')
print('two-variable forward and four-variable terminal real contractions; size-seven rank twelve, size-eight rank sixteen; five complete adjoints and their two size-eight restrictions')
print('ordinary real twenty-stage order thirteen: all 20299 original residuals enclose zero with absolute bound 6.82e-29; b C^5 A c^7 - 1/112 lies in (3.35591,3.35592)e-9')
