from chron import *
from functools import lru_cache
from math import prod
c,w,f=branchx()
h=g.h;dot,nz,sole=g.dot,g.nz,g.sole
V=[[t**k for k in range(6)]+[hh,ff,t*ff]for t,hh,ff in zip(c,h,f)];io=M(V[:9]).inv()
S=[X**j for j in range(6)]+[P([])]*3
def fit(j):
 y=[(dot(g.Ao[i],[v[j]for v in V])-S[j].integral()(c[i]))/nz(f[i])for i in g.ids]
 q=P(sole(g.vand(g.xr[:3],3),y[:3]))
 for t,z in zip(g.xr,y):assert 0 in q(t)-z
 return q
rh=[fit(j)for j in range(9)]
Ulow=M([[v.integral()(t)+ff*q(t)for v,q in zip(S,rh)]for t,ff in zip(c[9:],f[9:])])
E=[[p(t)+ff*q(t)for p,q in zip(ps,qs)]for t,ff in zip(c[9:],f[9:])]
I0=[p.integral()for p in ps];co=cross([q(g.s)for q in I0],[sum((q(x)/nz(f[i]*g.R.derivative()(x))for x,i in zip(g.xr,g.ids)),Z)for q in I0]);G=sum((a*p for a,p in zip(co,ps)),P([]));ip=G.integral()
Q=P(sole(g.vand(g.xr[:4],4),[-ip(c[i])/nz(f[i])for i in g.ids[:4]]))
for i in g.ids:assert 0 in ip(c[i])+f[i]*Q(c[i])
d=(ip(c[9])+f[9]*Q(c[9]))/nz(dot(co,E[0]))
T=[[Z]*11 for _ in range(11)];T[0][0]=d
W=M([[w[i]*q(c[i])for i in range(9,20)]for q in leg[:7]]+[[100*w[i]*f[i]*q(c[i])for i in range(9,20)]for q in leg[:3]])
wi=M([v[1:]for v in W.tolist()]).inv()
target=[]
for k in range(3):
 v0=d*E[0][k]
 rhs=[ints[i,k]-W[i,0]*v0 for i in range(10)]
 target.append([v0]+[v[0]for v in (wi*M([[v]for v in rhs])).tolist()])
for i in range(11):assert 0 in dot(co,[v[i]for v in target])-ip(c[9+i])-f[9+i]*Q(c[9+i])
for i in range(1,9):
 n=min(i+1,3);T[i][:n]=sole(M([v[:n]for v in E[:n]]).transpose(),[z[i]for z in target[:n]])
 for k in range(3):assert 0 in dot(T[i],[v[k]for v in E])-target[k][i]
for j in range(10):
 y=1-c[9+j];T[9][j]=(w[9+j]*y**2/2-sum((w[9+i]*(1-c[9+i])*T[i][j]for i in range(9)),Z))/nz(w[18]*(1-c[18]))
 T[10][j]=(w[9+j]*y-sum((w[9+i]*T[i][j]for i in range(10)),Z))/nz(w[19])
for i in (9,10):
 for k in range(3):assert 0 in dot(T[i],[v[k]for v in E])-target[k][i]
old=((Ulow-M(T)*M(V[9:]))*io).tolist()
tab=[v+[Z]*(20-len(v))for v in g.Ao]+[a+b for a,b in zip(old,T)]
def adj(j,A):return [sum((w[i]*(1-c[i])**j*A[i][k]for i in range(20)),Z)-w[k]*(1-c[k])**(j+1)/(j+1)for k in range(20)]
for j in (0,1):assert all(0 in z for z in adj(j,tab))
@lru_cache(None)
def trees(n):
 if n==1:return [()]
 def gen(total,low,t0):
  if not total:yield ();return
  for j in range(low,total+1):
   for t in trees(j):
    if j==low and t<t0:continue
    for rest in gen(total-j,j,t):yield(t,)+rest
 return list(gen(n-1,1,()))
@lru_cache(None)
def size(t):return 1+sum(map(size,t))
@lru_cache(None)
def den(t):return size(t)*prod(den(q)for q in t)
def profiles(A):
 @lru_cache(None)
 def ap(t):return [dot(row,val(t))for row in A]
 @lru_cache(None)
 def val(t):
  if not t:return [O]*20
  return [prod(vals,start=O)for vals in zip(*(ap(u)for u in t))]
 return val
B16=[[t**j for t in c]for j in range(8)]+[h,[z*z for z in h]]+[[u*t**j for u,t in zip(f,c)]for j in range(4)]+[[Z]*9+y for y in target[:2]]
b16=M([v[:16]for v in B16]);assert A('-1.994e-38')<b16.det()<A('-1.993e-38')
print('16 independent true columns; first-sixteen minor in (-1.994,-1.993)e-38')
rs=[adj(2,tab),[sum((w[i]*f[i]*tab[i][k]for i in range(20)),Z)for k in range(20)]]
ls=[sole(b16,[-dot(r,v)for v in B16])+[Z]*4 for r in rs]
tm=M([[O]*4,[1-x for x in c[-4:]],[(1-x)**2 for x in c[-4:]],f[-4:]])
assert A('-.000217')<tm.det()<A('-.000216')
print('four terminal patterns: determinant in (-.000217,-.000216)')
zs=[sole(tm,[Z,Z,int(k==0),int(k==1)])for k in range(2)]
A20=[list(row)for row in tab]
for i in range(16,20):
 for j in range(16):
  A20[i][j]+=(zs[0][i-16]*ls[0][j]+zs[1][i-16]*ls[1][j])/w[i]
def audit(a):
 V=profiles(a);count=0;nt=0
 for n in range(1,12):
  for t in trees(n):
   v=V(t);er=dot(w,v)-O/den(t)
   assert 0 in er and abs(er)<A('5e-23');nt+=1
   if n<=8:
    for k in range(15-n):
     err=dot(w,[x**k*z for x,z in zip(c,v)])-O*n/(den(t)*(n+k))
     assert 0 in err and abs(err)<A('1e-18')
    for k in range(11-n):
     err=dot(w,[x**k*z*ff for x,z,ff in zip(c,v,f)])
     assert 0 in err and abs(err)<A('1e-18')
    count+=1
 assert count==200 and nt==3047
 print('3047 original tree weights through 11; all admissible ordinary and once-marked moments on 200 originals through 8')
 t=(((), ((((), (), (), (), (), ()),),)),)
 assert size(t)==12
 d=dot(w,V(t))-O/den(t);assert A('1.89874e-6')<d<A('1.89875e-6')
 print('literal original size-12 discrepancy in (1.89874,1.89875)e-6')
if __name__=='__main__':audit(A20)
