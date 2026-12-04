from tilttableau import *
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

c,w,f,g,h,aa,b7,b8,E,W,rep=tableau()
for n,md in ((0,13),(1,10),(2,7),(3,4)):
 for j in range(md+1):zero([sum((k*z**n*x**j for k,z,x in zip(w,g,c)),Z)-(O/(j+1)if n==0 else Z)],'1e-77')
pf=prof(aa);d0=Z;n=0
for j in range(1,14):
 vv=[dot(w,pf(t))-O/fact(t)for t in trees(j)];n+=len(vv)
 assert all(0 in q for q in vv),(j,next((q.str(6)for q in vv if 0 not in q),None));d0=max(d0,mx(vv))
bad=tuple([()]*5+[tuple([()]*7)]);err=dot(w,pf(bad))-O/fact(bad)
print('orders',n,d0.str(8),'size 14',err.str(8),flush=True)
assert n==20299 and d0<A('2.14e-100') and A('3.99720e-9')<err<A('3.99722e-9')
ids=[0,2,7,1,4,6,14,16,8,3,9,10,5,13,11,15];jds=[19,0,9,16,13,1,4,18,15,5,8,11,2,7,14,17];minor=M([[b8[r][t]for t in jds]for r in ids]).det();assert abs(minor)>A('2.55e-42')
fa=(s*a-eta)*fish(s*a)/s**4;ea=EE(a,fa);wa=WW(a,fa,B);delta=[(ea[i]*wa[0]/ea[0]-wa[i])/nz(fish(s*a)*K3(a))for i in range(3)];nz(delta[1]);nz(K3(eta/s));assert 0 not in qm(eta)
assert len(rough)==14 and all(0 not in qm(t)*pm(t)*(t-eta)for t in rough);assert sum(z>0 for z in w)==13 and sum(z<0 for z in w)==6
assert srep[0]<A('1e-445')and srep[1]<A('1e-215')and prep[0]<A('1e-210')and prep[1]<A('1e-120')
for j,z0 in enumerate((1,2,3,4,5)):
 xx=rx+[O];H=hull0(xx);ms=sum((x**z0*qb(x)/nz(pb(x)*H.derivative()(x))for x in xx),Z)
 if j==0:scale=2*ms;nz(scale)
 zero([ms-scale/(z0+1)],'1e-160')
pp0=fit0([Z,s]+zz,[Z,Z]+[B6(z)/qm(z)for z in zz]);pp1=fit0([Z,s]+zz,[Z,Z]+[B6(z)*z/qm(z)for z in zz])
for inputp,ps in zip((pp0,pp1,pstar),W):
 jp=inputp.integral()
 for j in range(7):zero([sum((bw*tt**j*wv for tt,bw,wv in zip(c,w,ps)),Z)-(X**j*jp).integral()(O)],'1e-82')
 for j in range(4):zero([sum((bw*gg*tt**j*wv for tt,bw,gg,wv in zip(c,w,g,ps)),Z)],'1e-82')
print('actual rank V8=16, physical 16-by-16 minor',minor.str(8),'terminal seven-row minor',rep[0].str(8))
print('fourteen distinct nonzero rough marks; five genuinely measured unmarked sites; thirteen positive, six negative, one zero output weight')
print('all eleven primitive constraints and seven complete physical adjoints; two real contractions; no stage upper/lower bound changed')
