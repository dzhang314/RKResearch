from sing6tab import *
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
@lru_cache(None)
def size(t):return 1+sum(size(a)for a in t)
@lru_cache(None)
def fac(t):return size(t)*prod(fac(a)for a in t)
def prof(A):
 @lru_cache(None)
 def ea(t):return av(A,pf(t))
 @lru_cache(None)
 def pf(t):
  if not t:return [O]*len(A)
  v=ea(t[0])
  for a in t[1:]:v=[x*y for x,y in zip(v,ea(a))]
  return v
 return pf
c,bt,f,g,h,A0,B7,reps,lr,fs=tableau();pf=prof(A0)
for j,co,hx in [(0,13,0),(1,10,0),(2,7,0),(1,2,2),(0,1,3),(2,3,1)]:
 for r in range(co+1):zero([sum((w*gv**j*fv**hx*z**r for w,gv,fv,z in zip(bt,g,f,c)),Z)-(O/(r+1)if j==0 and hx==0 else Z)])
triple=nz(sum((bw*z**3 for bw,z in zip(bt,g)),Z));wrong=nz(sum((bw*z*z/nz(qm(t))for bw,z,t in zip(bt,g,c)),Z));right=sum((bw*z*z/nz(S1(t))for bw,z,t in zip(bt,g,c)),Z);zero([right])
print('s, n, m and the true elementary-mark scale',*[z.str(11)for z in(s,n,m,lam)]);print('scalar and terminal contractions',[[z.str(8)for z in cc[:2]]for cc in(cert1,cert3)]);print('distinct rough and model-annihilator poles',eta.str(8),zeta.str(8));print('rough triple moment, wrong-pole mark pairing',triple.str(10),wrong.str(10));print('physical suffix determinant and forbidden upper maximum',*[z.str(7)for z in reps])
mxerr=Z;cnt=0
for n0 in range(1,14):
 rr=[dot(bt,pf(t))-O/fac(t)for t in trees(n0)];cnt+=len(rr);zero(rr,'1e-85');mxerr=max(mxerr,mx(rr))
print('all original trees through thirteen',cnt,mxerr.str(9));assert cnt==20299
old=tuple([()]*5+[tuple([()]*7)]);zero([dot(bt,pf(old))-O/fac(old)]);t=tuple([()]*6+[tuple([()]*6)]);err=nz(dot(bt,pf(t))-O/fac(t));print('actual order-14 residual bTC^6Ac^6 minus 1/98',err.str(10))
vs=[pf(t)for j in range(1,9)for t in trees(j)]
def reveal(vs):
 B=[v.copy()for v in vs];ti=list(range(len(vs)));co=list(range(len(vs[0])));n=0
 while n<len(co):
  opts=[(abs(B[i][j]).lower(),i,j)for i in range(n,len(B))for j in range(n,len(co))if 0 not in B[i][j]]
  if not opts:break
  _,i,j=max(opts,key=lambda t:float(t[0]));B[i],B[n]=B[n],B[i];ti[i],ti[n]=ti[n],ti[i]
  for row in B:row[j],row[n]=row[n],row[j]
  co[j],co[n]=co[n],co[j];diag=nz(B[n][n])
  for i in range(n+1,len(B)):
   f=B[i][n]/diag
   for j in range(n+1,len(co)):B[i][j]-=f*B[n][j]
  n+=1
 return ti[:n],co[:n]
rs,cs=reveal(vs);det=M([[vs[i][j]for j in cs]for i in rs]).det();nz(det)
print('original V8 rank witness',len(rs),'minor',det.str(8));print('physical nonzero weights',sum(b>0 for b in bt),'positive,',sum(b<0 for b in bt),'negative')

v7=[pf(t)for j in range(1,8)for t in trees(j)];rr7,cc7=reveal(v7);assert len(rr7)==12;proof7=M([[v7[i][j]for j in cc7]for i in rr7]).det();nz(proof7);print('original V7 dimension',len(rr7),'minor',proof7.str(8))
