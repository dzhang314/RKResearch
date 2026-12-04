from tableau15r import *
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
assert len(roughcl)==15 and len(c)==20
assert len(b8)==15 and sum(t>0 for t in w)==14 and sum(t<0 for t in w)==5
assert min(abs(q-z)for i,q in enumerate(roughcl)for z in roughcl[:i])>A('.00231')
assert min(abs(q*z)for q,z in zip(f,w)if 0 not in q*z)>A('1.838e-6')
assert abs(M([v[:15]for v in b8]).det())>A('1.22e-40')
assert abs(M([v[:12]for v in b7]).det())>A('1e-50')
assert crep[0]<A('1e-330')and crep[1]<A('1e-90')and crep[2]>A('3.29e23')
assert cert2[0]<A('1e-100')and cert2[1]<A('1e-69')and A('-80.22')<cert2[2]<A('-80.21')
for ww,jp in zip(ws,intp):
 for j in range(7):zero([dot(w,[t**j*z for z,t in zip(ww,c)])-(jp*X**j).integral()(O)],'1e-46')
 for j in range(4):zero([sum((p*q*t**j*z for p,q,t,z in zip(w,f,c,ww)),Z)],'1e-46')
for n,lim in ((0,13),(1,11),(2,7),(3,3)):
 for j in range(lim+1):zero([sum((a*z**n*t**j for a,z,t in zip(w,f,c)),Z)-(O/(j+1)if n==0 else Z)],'1e-45')
pf=prof(aa);count=0;bound=Z
for j in range(1,14):
 rr=[dot(w,pf(t))-O/fact(t)for t in trees(j)];count+=len(rr)
 assert all(0 in z for z in rr)
 bound=max(bound,mx(rr))
bad=tuple([()]*5+[tuple([()]*7)]);dv=dot(w,pf(bad))-O/fact(bad)
assert count==20299 and bound<A('7.29e-38') and A('3.40780e-10')<dv<A('3.40781e-10')
f9=[cp(c,j)for j in range(9)]+[h]+[[z*t**k for z,t in zip(f,c)]for k in range(6)]+[ws[0]]
cols=[19,17,0,18,16,1,8,10,13,9,4,11,3,5,2,12,15]
assert abs(M([[v[i]for i in cols]for v in f9]).det())>A('1.4726e-48')
print('regular simple spectral inlet and genuine tenth-stage rank-one proportionality; eight-variable center displacement <1e-330, derivative norm <1e-90 on radius 1e-150')
print('fresh eleventh stage >0.34568; terminal cubic and last-five compatibility: four-variable displacement <1e-100, derivative norm <1e-69 on radius 1e-82')
print('fifteen distinct individual marks, fourteen positive weights and five negative weights; rough-clock separation >0.00231 and smallest marked mass >1.838e-6')
print('actual rank V8=15; a known size-nine minor of rank seventeen; all seven scalar and four marked primitive conditions are exact')
print('ordinary real twenty-stage order thirteen: all 20,299 original tree residuals enclose zero with absolute bound <7.29e-38; size-fourteen defect lies in (3.40780,3.40781)e-10')
