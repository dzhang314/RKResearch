from fractions import Fraction as R
from functools import reduce
def ext(B,d0,d1):
 class E:
  __slots__='a','b'
  def __init__(self,a=0,b=0):
   if isinstance(a,E):self.a,self.b=a.a,a.b
   else:self.a,self.b=B(a),B(b)
  def __add__(a,b):b=E(b);return E(a.a+b.a,a.b+b.b)
  __radd__=__add__
  def __neg__(a):return E(-a.a,-a.b)
  def __sub__(a,b):return a+(-E(b))
  def __rsub__(a,b):return E(b)-a
  def __mul__(a,b):
   if not isinstance(b,(int,R,B,E)):return NotImplemented
   b=E(b);return E(a.a*b.a+a.b*b.b*d0,a.a*b.b+a.b*b.a+a.b*b.b*d1)
  __rmul__=__mul__
  def inv(a):
   n=a.a*(a.a+a.b*d1)-a.b**2*d0;return E((a.a+a.b*d1)/n,-a.b/n)
  def __truediv__(a,b):return a*E(b).inv()
  def __rtruediv__(a,b):return E(b)*a.inv()
  def __pow__(a,n):
   if n<0:return a.inv()**(-n)
   v=E(1)
   while n:
    if n%2:v=v*a
    a=a*a;n//=2
   return v
  def __eq__(a,b):b=E(b);return a.a==b.a and a.b==b.b
  def __bool__(a):return bool(a.a)or bool(a.b)
 return E
def pp(p,t):
 s=t*0
 for q in reversed(p):s=s*t+q
 return s
def add(p,q,k=1):return [(p[j]if j<len(p)else 0)+k*(q[j]if j<len(q)else 0)for j in range(max(len(p),len(q)))]
def mul(p,q):
 o=[0]*(len(p)+len(q)-1)
 for j,k in enumerate(p):
  for i,z in enumerate(q):o[i+j]=o[i+j]+k*z
 return o
def ss(p,c):return [v*c for v in p]
def pri(p):return [p[0]*0]+[v/(j+1)for j,v in enumerate(p)]
def hull(s):return reduce(lambda p,t:mul(p,[-t,t*0+1]),s,[s[0]*0+1])
def inter(s,v):
 out=[s[0]*0]
 for j,t in enumerate(s):
  h=hull(s[:j]+s[j+1:]);out=add(out,h,v[j]/pp(h,t))
 return out
def dot(a,b):return sum((v*w for v,w in zip(a,b)),0)
def isin(x):
 if hasattr(x,'v'):return isin(x.v)
 if hasattr(x,'contains'):return 0 in x
 return x==0
def solve(M,t):
 n=len(M);a=[list(r)+[q]for r,q in zip(M,t)]
 for k in range(n):
  j=next(i for i in range(k,n)if not isin(a[i][k]));a[k],a[j]=a[j],a[k];p=a[k][k];a[k]=[x/p for x in a[k]]
  for j in range(n):
   if j==k:continue
   g=a[j][k];a[j]=[x-g*y for x,y in zip(a[j],a[k])]
 return [r[-1]for r in a]
def mod(p,q):
 m=len(q)-1;d=[0]*max(0,len(p)-m);r=p[:]
 for i in reversed(range(len(d))):
  k=r[i+m]/q[-1];d[i]=k
  for j,z in enumerate(q):r[i+j]=r[i+j]-k*z
 return d,r[:m]
def prefix(u,a,z,clock=None):
 T=type(z);o=z*0+1;ze=z*0;u=T(u);a=T(a);c=[ze,u,1-u,u,o];h=[ze,u**3/6,ze,ze,ze];mark=[ze,u*h[1]/2,(6-10*u)/1800,(-4+10*u)/1800,-o/180];ref=[[ze],[u/2,u/2],[u/6,(5-7*u)/6,o/6],[(5*u-5)/(-30),(-15*u+10)/(-30),-5*(7*u-2)/(-30),-(u-1)/2],[o/6,-(-20*u+15)/6,-5*(u-1)/6,-5*(u-1)/2,ze]]
 c=c+[a];hf=h+[ze];f=mark+[z];cs=[[t**j for t in c]for j in range(7)];ids=[2,3,4]
 def target(inp,base,d):
  re=[dot(row,inp)-b for row,b in zip(ref,base)];mask=ids[:d+1];v=[re[i]/f[i]for i in mask];p=inter([c[i]for i in mask],v)if d else[v[0]];beta=(re[1]-f[1]*pp(p,c[1]))/hf[1];out=[r+ff*pp(p,t)+beta*hh for r,ff,t,hh in zip(base,f,c,hf)];return out,p,beta
 bc=lambda j:[t**(j+1)/(j+1)for t in c]
 T3=target(cs[3],bc(3),0);T4=target(cs[4],bc(4),1);Tf=target(f,[ze]*6,1);T5=target(cs[5],bc(5),2);Tcf=target([s*q for s,q in zip(c,f)],[ze]*6,2)
 fi=cs[:5]+[hf,f];tg=[c,bc(1),[r+q for r,q in zip(bc(2),hf)],T3[0],T4[0],f,Tf[0]];r4=solve(fi[:6],[v[-1]for v in tg[:6]]);lo=dot(r4,f)-tg[6][-1];E=dot(r4,cs[5])-T5[0][-1];F=dot(r4,[x*n for x,n in zip(c,f)])-Tcf[0][-1];nd=[c[j]for j in [0,2,3,4,5]];ff=[f[j]for j in (0,2,3,4,5)];T4p=inter(nd,ff);G=hull(nd);JT=pri(T4p);JG=pri(G);XT=[ze]+T4p;JXT=pri(XT);N=add(ss(mul(T4p,add(JXT,[ze]+JT,-1)),E),add(mul(G,JT),mul(T4p,JG),-1),T4p[-1]*E-F)
 return locals()
def pure(a=R(28,25)):
 B=ext(R,-R(1,5),R(1));u=B(0,1);lo=lambda z:prefix(u,B(a),B(z))['lo'];l0=lo(0);hi=lo(1);mi=lo(-1);l1=(hi-mi)/2;l2=(hi+mi)/2-l0;E=ext(B,-l0/l2,-l1/l2);z=E(0,1);f=prefix(E(u),E(a),z);N=f['N'];Q,r=mod(N,[E(0)]*4+[E(1),E(-2),E(1)]);assert all(not y for y in r)and len(Q)==5;v=Q[3]/(2*Q[4]);r=(Q[2]/Q[4]-v*v)/2;K=[r,v,E(1)];chk=add(Q,mul(K,K),-Q[4]);assert all(not y for y in chk)and bool(Q[4]);return locals()
if __name__=='__main__':
 a=pure();print('exact quartic is the square of a monic quadratic times a nonzero field scalar')
