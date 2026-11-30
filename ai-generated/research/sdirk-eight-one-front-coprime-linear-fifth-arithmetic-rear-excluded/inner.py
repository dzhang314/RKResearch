from field import *
from time import monotonic
from flint import fmpz_mpoly_ctx
def pair(z):
 den,ss=base(z);C=fmpz_mpoly_ctx.get(('g','s'));a,b=(C.from_dict({(i,k):w for (j,i,k,vv),w in ss.items() if vv==v}) for v in range(2));cd=gcd(int(a.content()),int(b.content()));return (a//cd,b//cd)
def Kmul(x,y):
 a,b=x;c,d=y;return a*c+2*b*d,a*d+b*c
def prime(x):
 a,b=x;d=gcd(int(a.content()),int(b.content()));return a//d,b//d
def power(x,n):
 if n==0:return x[0]*0+1,x[0]*0
 h=power(x,n//2);v=Kmul(h,h);return Kmul(v,x) if n%2 else v
def mult(*xs):
 q=power(xs[0],0)
 for x in xs:q=Kmul(q,x)
 return q
def divpair(f,h):
 a,b=h;d=a*a-2*b*b;dd=d.content();dv=d//dd;v=Kmul(f,(a,-b));cc=tuple(z//dv for z in v);assert all(c*dv==z for c,z in zip(cc,v));p=prime(cc);assert prime(Kmul(h,p))==prime(f);return p
def saturated():
 a,b,pr=liftresultant();f=(a,b)
 E,T,F,ss=source();U=pair(ss['pole']);hh=mult(pair(ss['aG']),pair(ss['sG']));cu=divpair(U,hh);print('genuine two-anchor/pole',hh[0].degrees(),cu[0].degrees(),flush=True)
 # Sequential division limits intermediate coefficient heights.
 st=monotonic();r=f
 for nm,n,h in [('g',19,pair(ss['g'])),('U',3,U),('q(x)',2,pair(ss['qx'])),('front-L product',5,hh)]:
  for k in range(n):r=divpair(r,h)
  print('original inner cut',nm,n,r[0].degrees(),flush=True)
 assert r[0].degrees()==r[1].degrees()==(167,67)
 return E,r,ss,pr
