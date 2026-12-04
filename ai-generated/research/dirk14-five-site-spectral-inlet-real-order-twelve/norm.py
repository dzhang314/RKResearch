from flint import fmpq as Q, fmpq_poly as P,fmpq_mat as M
from math import prod
O=Q(1);X=P([0,1]);s=Q(923664805205,10**12);al=Q(-309,2500);be=Q(-493,10000)
def sole(a,b):return list(M(a).solve(M([[v]for v in b])))
leg=[P([1]),2*X-1]
for k in range(1,8):leg.append(((2*k+1)*(2*X-1)*leg[k]-k*leg[k-1])/(k+1))
chi=(leg[6]+leg[7])/(leg[6]+leg[7])(s);X2=X*(X-s);ks=[]
for k in range(5):
 ip=(X2*X**k).integral();q,rem=divmod(ip-ip(s)*chi,X2);assert not rem;ks.append(q-al*X**k-be*X**(k+1))
mom=[O]+sole([[p[i]for i in range(1,6)]for p in ks],[-p[0]for p in ks])
def nu(p):return sum((z*w for z,w in zip(p.coeffs(),mom)),Q(0))
K2=X**2-s*X+s*s/5;wpol=[K2,2*X-s]
piv=[[nu(q*X**i)for i in(0,1)]for q in wpol]
J0=P(sole(piv,[-nu(q*X**3)for q in wpol])+[Q(0),O]);J1=P(sole(piv,[-nu(q*X**2)for q in wpol])+[O])
class E:pass # forward declaration for the quadratic extension in scalar method dispatch
class R:
 def __init__(o,n=0,d=1):
  if isinstance(n,R):o.n,o.d=n.n,n.d;return
  if not isinstance(n,P):n=P([n])
  if not isinstance(d,P):d=P([d])
  if not d:raise ZeroDivisionError
  g=n.gcd(d);o.n=n//g;o.d=d//g
  k=o.d.leading_coefficient();o.n=o.n/k;o.d=o.d/k
 def __neg__(o):return R(-o.n,o.d)
 def __add__(o,v):
  if isinstance(v,E):return NotImplemented
  v=R(v);return R(o.n*v.d+o.d*v.n,o.d*v.d)
 __radd__=__add__
 def __sub__(o,v):return o+-v
 def __rsub__(o,v):return v+-o
 def __mul__(o,v):
  if isinstance(v,E):return NotImplemented
  v=R(v);return R(o.n*v.n,o.d*v.d)
 __rmul__=__mul__
 def inv(o):return R(o.d,o.n)
 def __truediv__(o,v):return o*R(v).inv() if not isinstance(v,E) else NotImplemented
 def __rtruediv__(o,v):return o.inv()*v
 def __pow__(o,k):return R(o.n**k,o.d**k)
a=R(X);a0=a*s;j2=-R(J0(s*X),J1(s*X));j1=R(J0[1])+j2*J1[1]
c1=(j2+a0)/s;c0=(j1+(j2+a0)*a0)/(s*s)
class E:
 def __init__(o,a=0,b=0):
  if isinstance(a,E):o.a,o.b=a.a,a.b;return
  o.a=R(a);o.b=R(b)
 def __neg__(o):return E(-o.a,-o.b)
 def __add__(o,v):
  if not isinstance(v,E):return E(o.a+v,o.b)
  return E(o.a+v.a,o.b+v.b)
 __radd__=__add__
 def __sub__(o,v):return o+-v
 def __rsub__(o,v):return v+-o
 def __mul__(o,v):
  if not isinstance(v,E):return E(o.a*v,o.b*v)
  b=o.b*v.b
  return E(o.a*v.a-c0*b,o.a*v.b+o.b*v.a-c1*b)
 __rmul__=__mul__
 def conjugate(o):return E(o.a-c1*o.b,-o.b)
 def norm(o):return o.a**2-o.a*o.b*c1+o.b**2*c0
 def inv(o):return o.conjugate()*o.norm().inv()
 def __truediv__(o,v):return o*(v.inv()if isinstance(v,E)else R(v).inv())
 def __rtruediv__(o,v):return o.inv()*v
 def __pow__(o,k):
  h=E(1)
  for i in range(k):h=h*o
  return h
def ev(p,z):
 r=0
 for co in p.coeffs()[::-1]:r=z*r+co
 return r
kq=[nu(K2*X**j)for j in range(3)]
mj=R(nu(J0))+j2*nu(J1)
def mark(t):
 rx=s*t
 return (rx*mj)/(1800*(kq[2]+(j2+rx)*kq[1]+(j1+rx*j2+rx**2)*kq[0]))
b=E(0,1);fa=mark(a);fb=mark(b)
K=(X-1)*(X**2-X+O/5);N=X*K
Ps=[N,X*N,-X*(X-1)*(2*X-1)/180];Qs=[P([]),P([]),X-1];JP=[p.integral()for p in Ps];B=[(X-1)*(18*O/5),6*X**2-X*(36*O/5)+6*O/5,-X**2+X*(3*O/2)-O/2]
def v(p,q,t,z):return [ev(g,t)+z*ev(h,t)for g,h in zip(p,q)]
def gate():
 ea,wa=v(Ps,Qs,a,fa),v(JP,B,a,fa);lb=wa[0]/ea[0]
 eta=[(lb*e-w)/(fa*ev(K,a))for e,w in zip(ea,wa)]
 eb,wb=v(Ps,Qs,b,fb),[w+fb*ev(K,b)*q for w,q in zip(v(JP,B,b,fb),eta)]
 det=sum((ea[i]*(eb[j]*wb[k]-eb[k]*wb[j])for i,j,k in[(0,1,2),(1,2,0),(2,0,1)]),E())
 res=det.norm().n;return res.factor_squarefree()[1]
