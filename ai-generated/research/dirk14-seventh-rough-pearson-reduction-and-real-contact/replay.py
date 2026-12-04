from nineanchor import *
from ninefull import zero,av,dp
@lru_cache(None)
def trees(n):
 if n==1:return ((),)
 small=[(k,t)for k in range(1,n)for t in trees(k)]
 def sub(k,i):
  if k==0:yield ();return
  for j in range(i,len(small)):
   h,t=small[j]
   if h>k:break
   for q in sub(k-h,j):yield(t,)+q
 return tuple(sub(n-1,0))
@lru_cache(None)
def size(t):return 1+sum(size(q)for q in t)
@lru_cache(None)
def fact(t):return size(t)*prod(fact(q)for q in t)
def cols(a):
 @lru_cache(None)
 def adv(t):return av(a,pf(t))
 @lru_cache(None)
 def pf(t):
  if not t:return[O]*20
  u=adv(t[0])
  for q in t[1:]:u=[v*w for v,w in zip(u,adv(q))]
  return u
 return pf
if __name__=='__main__':
 c,bw,f,g,h,a,Q=anchor();pf=cols(a);er=Z;n=0
 for j,k,ff in [(0,13,0),(1,10,0),(2,7,0),(1,2,2),(0,1,3),(2,3,1)]:
  for t in range(k+1):zero([sum((B*y**j*z**ff*cp**t for B,y,z,cp in zip(bw,g,f,c)),Z)-(O/(t+1)if not j and not ff else Z)])
 tq=nz(sum((b*t**3 for b,t in zip(bw,g)),Z));stack=[0]*14
 for k in range(1,14):
  dd=[dp(bw,pf(t))-O/fact(t)for t in trees(k)];n+=len(dd);zero(dd,'1e-43');er=max(er,max(abs(z).upper()for z in dd));stack[k]=len(dd)
 assert n==20299;print('all original rooted trees',stack[1:],n,'maximum outward error',er.str(10))
 old=tuple([()]*5+[tuple([()]*7)]);zero([dp(bw,pf(old))-O/fact(old)]);t=tuple([()]*6+[tuple([()]*6)]);res=nz(dp(bw,pf(t))-O/fact(t));print('order-14 b^T C^6 A c^6 minus 1/98',res.str(12));print('rough triple mark',tq.str(10),'physical weights sign +,-,0',sum(b>0 for b in bw),sum(b<0 for b in bw),sum(b.is_zero()for b in bw))
