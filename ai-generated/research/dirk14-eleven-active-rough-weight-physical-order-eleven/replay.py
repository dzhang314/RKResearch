from geometry import *
from functools import lru_cache
from math import prod
# Low physical inputs, and their unary outputs on each species.
V=[[t**k for k in range(6)]+[hh,ff,t*ff]for t,hh,ff in zip(c,h,f)]
oldout=[[dot(row,[v[k]for v in V])for k in range(9)]for row in Ao]
SS=[X**k for k in range(6)]+[P([])]*3
def recover(low):
 a=g.sole(vand(xr[:3],3),low[:3]);fit=P(a)
 for x,t in zip(xr,low):assert 0 in fit(x)-t
 return fit
rh=[recover([(oldout[i][j]-SS[j].integral()(c[i]))/nz(f[i])for i in ids])for j in range(9)]
VL=M(V[9:]);io=M(V[:9]).inv()
Ulow=M([[SS[k].integral()(t)+ff*rh[k](t)for k in range(9)]for t,ff in zip(c[9:],f[9:])])
# The three true inputs with v_old=0 and exact model P_i.
E=[[p(t)+ff*q(t)for p,q in zip(ps,qs)]for ff,t in zip(f[9:],c[9:])]
target=[]
for p in ps:
 ip=p.integral()
 yv=[Z,I(U*ip)/nz(mwgt[3]*U(ys))]
 tests=[pr*X**j for j in range(3)]
 cm=M([[w[k+9]*fn(c[k+9])for k in range(2,5)]for fn in tests])
 yv+=sole(cm,[I(fn*ip)-dot(yv,[w[k+9]*fn(c[k+9])for k in range(2)])for fn in tests])
 nrhs=[I(X**j*ip)-dot(yv,[w[k+9]*c[k+9]**j for k in range(5)])for j in range(6)]
 rv=sole(M([[w[k+14]*c[k+14]**j for k in range(6)]for j in range(6)]),nrhs)
 target.append(yv+rv)
 for j in range(7):
  assert 0 in dot(yv+rv,[w[i]*c[i]**j for i in range(9,20)])-I(X**j*ip)
 for j in range(3):assert 0 in dot(rv,[w[i]*f[i]*c[i]**j for i in range(14,20)])
Vtar=M(target).transpose().tolist()
T=[[Z]*11 for _ in range(11)]
for i in range(1,9):
 n=min(3,i+1);D=M([row[:n]for row in E[:n]]).transpose();T[i][:n]=sole(D,Vtar[i][:n])
 for j in range(3):assert 0 in dot(T[i],[row[j]for row in E])-Vtar[i][j]
for j in range(10):
 yj=1-c[9+j]
 rhs=w[9+j]*yj**2/2-sum((w[9+i]*(1-c[9+i])*T[i][j]for i in range(9)),Z)
 T[9][j]=rhs/nz(w[18]*(1-c[18]))
 T[10][j]=(w[9+j]*yj-sum((w[9+i]*T[i][j]for i in range(10)),Z))/nz(w[19])
for i in (9,10):
 for k in range(3):assert 0 in dot(T[i],[v[k]for v in E])-Vtar[i][k]
pre=((Ulow-M(T)*VL)*io).tolist();tab=[row+[Z]*(20-len(row))for row in Ao]+[q+t for q,t in zip(pre,T)]
def adj(j,tab):
 return [sum((w[i]*(1-c[i])**j*tab[i][k]for i in range(20)),Z)-w[k]*(1-c[k])**(j+1)/(j+1)for k in range(20)]
for j in (0,1):assert all(0 in a for a in adj(j,tab))
@lru_cache(None)
def trees(n):
 if n==1:return [()]
 def inner(k,low,tie):
  if k==0:yield ();return
  for j in range(low,k+1):
   for t in trees(j):
    if j==low and t<tie:continue
    for b in inner(k-j,j,t):yield (t,)+b
 return list(inner(n-1,1,()))
@lru_cache(None)
def size(t):return 1+sum(map(size,t))
@lru_cache(None)
def den(t):return size(t)*prod(den(q)for q in t)
def profiles(tab):
 @lru_cache(None)
 def ap(t):
  return [dot(row,v(t))for row in tab]
 @lru_cache(None)
 def v(t):
  if not t:return [O]*20
  return [prod(z,start=O)for z in zip(*(ap(q)for q in t))]
 return v

basis=[[t**j for t in c]for j in range(8)]+[h,[t*t for t in h]]+[[v*t**j for v,t in zip(f,c)]for j in range(4)]+[[Z]*9+row for row in target]
m=M([v[:17]for v in basis]);assert A("1.0514e-43")<m.det()<A("1.0516e-43")
rows=[adj(2,tab),[sum((w[i]*f[i]*tab[i][k]for i in range(20)),Z)for k in range(20)]]
ls=[sole(m,[-dot(d,v)for v in basis])+[Z]*3 for d in rows]
zm=M([[O]*4,[1-x for x in c[-4:]],[(1-x)**2 for x in c[-4:]],f[-4:]])
zz=[sole(zm,[Z,Z,(O if j==0 else Z),(O if j==1 else Z)])for j in range(2)]
tab2=[list(row)for row in tab]
for i in range(16,20):
 for k in range(17):
  tab2[i][k]+=(zz[0][i-16]*ls[0][k]+zz[1][i-16]*ls[1][k])/w[i]

v=profiles(tab2)
feats=0
for n in range(1,12):
 for t in trees(n):
  value=v(t);err=dot(w,value)-O/den(t)
  assert 0 in err and abs(err).upper()<A("1e-11")
  if n<=8:
   for j in range(15-n):
    dev=dot(w,[x**j*q for x,q in zip(c,value)])-(O*n/den(t))/(n+j)
    assert 0 in dev and abs(dev).upper()<A("1e-10")
   for j in range(11-n):
    dev=dot(w,[x**j*f0*q for x,q,f0 in zip(c,value,f)])
    assert 0 in dev and abs(dev).upper()<A("1e-10")
   feats+=1
assert feats==200 and sum(len(trees(n))for n in range(1,12))==3047
check=((),(),(((),(),()),((),(),())))
assert size(check)==12
bad=dot(w,v(check))-O/den(check)
assert A("5.2589e-7")<abs(bad)<A("5.2592e-7")
print("All fourteen scalar moments; five shifted measured sites and six new rough sites, with all eleven rough weights nonzero and eighteen live physical stages.")
print("A sign-isolated extra inlet parameter pays the full eighth-profile chronology. All 200 original profiles through eight satisfy every ordinary and once-marked moment allowed through order fourteen.")
print("Seventeen actual through-eighth vectors on the first seventeen rows have determinant in (1.0514e-43,1.0516e-43).")
print("A real four-row correction preserves the eighth profiles and proves order eleven. All 3047 original elementary weights through order eleven independently cross-check.")
print("An original order-twelve elementary-weight defect has magnitude in (5.2589e-7,5.2592e-7); this is not an improved upper bound.")
