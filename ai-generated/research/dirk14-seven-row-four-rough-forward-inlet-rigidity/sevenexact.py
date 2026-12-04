# Four rough sites before the first clean site; exact real seven-row prefix and scalar family
from flint import arb as A,arb_mat as M,arb_poly as P,ctx
ctx.dps=300
Z=A(0);O=A(1);WIDTH=8
def nz(x):assert 0 not in x;return x
class D:
 __slots__=('v','d')
 def __init__(a,v,ds=None):a.v=v;a.d=ds
 def __neg__(a):return D(-a.v,None if a.d is None else [-x for x in a.d])
 def __add__(a,b):
  if not isinstance(b,D):return D(a.v+b,a.d)
  if a.d is None:return D(a.v+b.v,b.d)
  if b.d is None:return D(a.v+b.v,a.d)
  return D(a.v+b.v,[x+y for x,y in zip(a.d,b.d)])
 __radd__=__add__
 def __sub__(a,b):return a+(-b)
 def __rsub__(a,b):return -a+b
 def __mul__(a,b):
  if not isinstance(b,D):return D(a.v*b,None if a.d is None else [x*b for x in a.d])
  if a.d is None:return b*a.v
  if b.d is None:return a*b.v
  return D(a.v*b.v,[a.v*y+b.v*x for x,y in zip(a.d,b.d)])
 __rmul__=__mul__
 def inv(a):
  z=O/nz(a.v);return D(z,None if a.d is None else [-z*z*d for d in a.d])
 def __truediv__(a,b):return a*(b.inv()if isinstance(b,D)else O/b)
 def __rtruediv__(a,b):return a.inv()*b
 def __pow__(a,k):
  z=D(O)
  for _ in range(k):z=z*a
  return z
def dd(a):return a if isinstance(a,D)else D(a if isinstance(a,A)else A(a))
def ds(a):return a.d if a.d is not None else [Z]*WIDTH
def dot(x,y):return sum((z*w for z,w in zip(x,y)),D(Z))
def lin(rows,b):
 rows=[[dd(v)for v in rr]for rr in rows];b=[dd(v)for v in b]
 m=M([[x.v for x in rr]for rr in rows]);xs=m.solve(M([[v.v]for v in b])).entries()
 if all(v.d is None for v in b)and all(x.d is None for rr in rows for x in rr):return list(map(D,xs))
 dx=m.solve(M([ds(v-dot(rr,xs))for v,rr in zip(b,rows)])).tolist()
 return [D(z,w)for z,w in zip(xs,dx)]
def mul(p,q):
 r=[D(Z)]*(len(p)+len(q)-1)
 for i,aa in enumerate(p):
  for j,bb in enumerate(q):r[i+j]=r[i+j]+aa*bb
 return r
def hull(xs):
 p=[D(O)]
 for z in xs:p=mul(p,[-z,D(O)])
 return p
def roweval(ts,ret=False):
 t0,t1,t2,t3,t4=ts;c=[D(Z),*ts,D(O)];e=[D(O)if j==1 else D(Z)for j in range(7)];h=t0**3/6;f=[D(Z)]*7;f[1]=h*t0/2;R=[[D(Z)]*7 for _ in range(7)];R[1][:2]=[t0/2]*2
 def va(xs,k):return [[t**j for t in xs]for j in range(k+1)]
 def vals(t,k):return [t**(j+1)/(j+1)for j in range(k+1)]
 ix=[0,2,3,4,5,6];ww=lin(va([c[i]for i in ix],5),vals(D(O),5))
 for j,v in zip(ix,ww):R[6][j]=v
 R[2][:3]=lin(va(c[:3],2),vals(t1,2));f[2]=h*R[2][1];ka=(dot(R[2],[t**3 for t in c])-t1**4/4)/f[2]
 R[3][:4]=lin(va(c[:4],2)+[[t**3-ka*h*a for t,a in zip(c[:4],e[:4])]],vals(t2,3));f[3]=h*R[3][1]
 f[4:6]=lin([[ww[3],ww[4]],[ww[3]*t3,ww[4]*t4]],[-(ww[1]*f[2]+ww[2]*f[3]),-(ww[1]*t1*f[2]+ww[2]*t2*f[3])])
 def rough(i):
  t=c[i];r=va(c[:i+1],3)+[e[:i+1]];bv=vals(t,2)+[t**4/4+ka*f[i],f[i]/h]
  if i==5:r+=[f[:i+1]];bv+=[f[i]*alf(t)]
  R[i][:i+1]=lin(r,bv)
 rough(4)
 def fit(y):
  a,b=[y[i]/f[i]for i in (2,3)];return lambda t:a+(b-a)*(t-t1)/(t2-t1)
 c4=[t**4 for t in c];alf=fit([dot(r,f)for r in R]);al4=fit([dot(r,c4)-t**5/5 for t,r in zip(c,R)]);rough(5)
 return c,f,R,ww,ka,[dot(R[4],f)/f[4]-alf(t3),(dot(R[4],c4)-t3**5/5)/f[4]-al4(t3),(dot(R[5],c4)-t4**5/5)/f[5]-al4(t4)]
def equations(u,ret=False):
 ts=u[:5];s,n,m,tau=u[5:];c,f,R,w,ka,lo=roweval(ts);r=c[2:6];cr=[s*z for z in r];p=hull(cr)
 from math import prod
 for i,z in enumerate(r):
  cprod=prod((z-k for j,k in enumerate(r)if j!=i),start=D(O));q=hull([v for j,v in enumerate(cr)if j!=i]);a=s*tau*f[i+2]/cprod
  for j,y in enumerate(q):p[j]=p[j]+a*y
 q=mul(hull([D(Z),D(O),s,n,m]),p)
 high=[sum((z/(i+j+1)for j,z in enumerate(q)),D(Z))for i in range(5)]
 if ret:return c,f,R,w,ka,lo,p,q,high
 return lo+high
def isolated(p,z):
 a=A(str(z)) - A('.0000001');b=A(str(z)) + A('.0000001');sg=p(a)>0;assert (sg and p(b)<0)or (p(a)<0 and p(b)>0),(z,a,b,p(a),p(b))
 for _ in range(600):
  g=((a+b)/2).mid();v=p(g)
  if 0 in v:break
  if(v>0)==sg:a=g
  else:b=g
 return a.union(b)
def origprefix(u):
 from functools import lru_cache
 c,f,R,w,ka,lo,pc,q,high=equations([D(z)for z in u],True)
 c=[t.v for t in c];f=[t.v for t in f];R=M([[t.v for t in row]for row in R]);s=u[5];ps=P([z.v for z in pc]);one=M([[O]]*7);cc=M([[t]for t in c]);ss=R*one;assert all(0 in q for q in(ss-cc).entries());hh=(R*M([[t*t]for t in c])-M([[t**3/3]for t in c])).entries();ff=(R*M([[z]for z in hh])).entries();assert all(0 in a-b for a,b in zip(ff,f)) and all(0 in q for j,q in enumerate(hh)if j!=1)
 def ranksafe(cols,rhs):
  from itertools import combinations
  n=len(cols);f=M([[v[i]for v in cols]for i in range(7)])
  for ids in combinations(range(7),n):
   m=M([f.tolist()[j]for j in ids])
   if 0 not in m.det():break
  else:assert False,'rank'
  for aa in rhs:
   v=m.solve(M([[aa[j]]for j in ids]));assert all(0 in t for t in (f*v-M([[z]for z in aa])).entries())
 cs=[k for k in c];F=[[],[()]];order={():1}
 for n in range(2,8):
  old=[t for grp in F for t in grp]
  def rec(rem,j):
   if not rem:yield ();return
   for k in range(j,len(old)):
    t=old[k];s0=order[t]
    if s0<=rem:
     for tail in rec(rem-s0,k):yield(t,)+tail
  F.append(list(rec(n-1,0)))
  for t in F[-1]:order[t]=n
 @lru_cache(None)
 def fact(t):
  from math import prod
  return order[t]*prod(fact(v)for v in t)
 @lru_cache(None)
 def weight(t):
  if not t:return [O]*7
  z=[O]*7
  for v in t:
   av=(R*M([[k]for k in weight(v)])).entries();z=[a*b for a,b in zip(z,av)]
  return z
 for z in f[2:6]:nz(z)
 for i in range(7):
  for j in range(i):nz(c[i]-c[j])
 for n in range(1,8):
  err=[[a-b**(n-1)*n/fact(t)for a,b in zip(weight(t),c)]for t in F[n]]
  if n<=3:
   assert all(0 in q for row in err for q in row)
  else:
   cols=[hh]
   if n>=5:cols.append(f)
   if n>=6:cols.append([a*b for a,b in zip(c,f)])
   if n==7:cols=[hh]+[[a*b**j/(b+2)for a,b in zip(f,c)]for j in range(4)]
   ranksafe(cols,err)
  assert all(0 in z[i]for z in err for i in(0,6))
 return [len(grp)for grp in F[1:]], [z.v for z in lo]
