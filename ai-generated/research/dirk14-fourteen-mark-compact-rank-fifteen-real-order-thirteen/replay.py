from axistableau import *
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
assert n==20299 and d0<A('6.99e-121') and A('2.32511e-6')<err<A('2.32512e-6')
ind=list(range(14))+[16];ids=list(range(15));minor=M([[b8[r][t]for t in ids]for r in ind]).det();print('actual V8 minor',minor.str(10));nz(minor)
la0,beta0=lam,beta
for j in range(5):
 p=X**(j+1)*(X-s);jp=p.integral();m5=sum((p(t)/(fish(t)*hull0(anc[:5]).derivative()(t))for t in anc[:5]),Z);m6=sum((jp(t)/(fish(t)*B6.derivative()(t))for t in anc[:6]),Z);zero([m6-lam*jp(s)-beta*m5],'1e-130')
sf1=EE(a,(s*a-eta)*fish(s*a)/s**4);wf1=WW(a,(s*a-eta)*fish(s*a)/s**4,B);nz(sf1[1]*wf1[0]/sf1[0]-wf1[1]);nz(K3(eta/s));nz(qm(eta));nz(pstar.integral()(s))
for j in range(1,6):
 xx=rx+[O];H=hull0(xx);zj=sum((x**j*qb(x)/nz(pb(x)*H.derivative()(x))for x in xx),Z)
 if j==1:scale=zj/bm[1];nz(scale)
 zero([zj-scale*bm[j]],'1e-130')
v=(1-mu)/t;M1=[bm[j+2]-v*bm[j+1]for j in range(3)];M2=[bm[j+3]-v*bm[j+2]for j in range(3)];I=[-v**(j+3)/((j+2)*(j+3))for j in range(3)];zero([M([M1,M2,I]).det()],'1e-150');nz(M([M1[:2],M2[:2]]).det())
pp0=fit0([Z,s]+zz,[Z,Z]+[B6(z)/qm(z)for z in zz]);pp1=fit0([Z,s]+zz,[Z,Z]+[B6(z)*z/qm(z)for z in zz]);en=[]
for inputp,ps in zip((pp0,pp1,pstar),W):
 jp=inputp.integral()
 for j in range(7):en.append(sum((bw*tt**j*wv for tt,bw,wv in zip(c,w,ps)),Z)-(X**j*jp).integral()(O))
 for j in range(4):en.append(sum((bw*gg*tt**j*wv for tt,bw,gg,wv in zip(c,w,g,ps)),Z))
zero(en,'1e-110')
print('seven full adjoint repair determinant',rep[0].str(9),'marked gamma',rep[1].str(9),'forbidden entries',rep[2].str(5))
print('physical weights',sum(z>0 for z in w),'positive,',sum(z<0 for z in w),'negative;',len(rough),'distinct rough clocks; beta',beta.str(9),'theta',th.str(9))
print('sixteen-variable contraction displacement, derivative bound, unscaled determinant',*[v.str(6)for v in report])
