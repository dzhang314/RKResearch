"""Exact rational/algebraic scalar and chronological guards for an equal-clock signed split."""
from fractions import Fraction as Q
from math import isqrt,prod
import sympy as s
X=s.Symbol("X")
E=Q(11,20);S=Q(9,20);EPS=Q(1,10**15)
J=list(map(Q,[-Q(1,132),Q(5,33),-Q(10,11),Q(25,11),-Q(5,2),1]))
REST=(0,1,3)
INIT=[(Q(a,1000),Q(b,1000))for a,b in [(84,86),(265,267),(499,501),(734,735),(915,916)]]
def co(f):return [Q(x)for x in s.Poly(f,X).all_coeffs()[::-1]]
def expr(P):return sum(a*X**j for j,a in enumerate(P))
def ev(P,x):
 r=0
 for a in reversed(P):r=r*x+a
 return r
def pad(P,n):return list(P)+[0]*(n-len(P))
def add(P,B):return [a+b for a,b in zip(pad(P,max(len(P),len(B))),pad(B,max(len(P),len(B))),strict=True)]
def sc(P,a):return [a*x for x in P]
def mul(P,B):
 R=[0]*(len(P)+len(B)-1)
 for i,x in enumerate(P):
  for j,y in enumerate(B):R[i+j]+=x*y
 return R
def nod(V):
 P=[1]
 for x in V:P=mul(P,[-x,1])
 return P
def ip(P):return [0]+[Q(1,j+1)*c for j,c in enumerate(P)]
def ell(P):return sum(Q(1,(j+1)*(j+2))*c for j,c in enumerate(P))
def cif(P,r):
 v=P[-1];out=[v]
 for a in P[-2:0:-1]:
  v=a+r*v;out.append(v)
 return out[::-1]
def rem(P,B):
 W=list(P);n=len(B)-1;assert B[-1]==1
 while len(W)>n:
  a=W.pop()
  for i,b in enumerate(B[:-1]):W[len(W)-n+i]-=a*b
 return pad(W,n)
def invmul_mod(A,b,P):
 # Solve (A X) mod P = b, for degree-2 X by exact Cramer's rule.
 n=len(P)-1;assert n==3
 cols=[rem([0]*i+A,P)for i in range(n)];BB=rem(b,P)
 d=det(cols)
 out=[]
 for i in range(n):out.append(det(cols[:i]+[BB]+cols[i+1:])/d)
 return out
def det(M):
 a,b,c=M
 return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])

Q0=ell(J)/J[0]
nu=lambda f:ell(f)-Q0*f[0]
U=[sum(J[i+j+1]*nu([0]*j+[1])for j in range(5-i))for i in range(5)]
Z=co(s.invert((X-E)*(X-S)*expr(U),expr(J),X))
T5=add(J,sc(Z,EPS))
N7=mul(nod([E,S]),T5)

class I:
 __slots__=("lo","hi")
 def __init__(self,a,b=None):
  W=1<<384;a=Q(a);b=a if b is None else Q(b)
  self.lo=Q((a*W).numerator//(a*W).denominator,W)
  self.hi=Q(-((-b*W).numerator//(-b*W).denominator),W)
  assert self.lo<=self.hi
 @staticmethod
 def box(a):return a if isinstance(a,I) else I(a)
 def __add__(self,b):
  b=I.box(b);return I(self.lo+b.lo,self.hi+b.hi)
 __radd__=__add__
 def __neg__(self):return I(-self.hi,-self.lo)
 def __sub__(self,b):return self+-I.box(b)
 def __rsub__(self,b):return I.box(b)+-self
 def __mul__(self,b):
  b=I.box(b);v=[x*y for x in (self.lo,self.hi) for y in (b.lo,b.hi)]
  return I(min(v),max(v))
 __rmul__=__mul__
 def __truediv__(self,b):
  b=I.box(b);assert b.lo*b.hi>0,("live interval denominator required",b.show())
  v=[x/y for x in (self.lo,self.hi) for y in (b.lo,b.hi)]
  return I(min(v),max(v))
 def __rtruediv__(self,b):return I.box(b)/self
 def __pow__(self,n):
  v=I(1)
  for _ in range(n):v=v*self
  return v
 def sqrt(self):
  D=1<<384
  assert self.lo>0
  f=lambda a:isqrt((a*D**2).numerator//(a*D**2).denominator)
  return I(Q(f(self.lo),D),Q(f(self.hi)+1,D))
 def sign(self):
  return 1 if self.lo>0 else -1 if self.hi<0 else 0
 def show(self):return (float(self.lo),float(self.hi))

def bracket(P,l,h,k=240):
 a=ev(P,l);b=ev(P,h)
 assert a*b<0
 for _ in range(k):
  m=(l+h)/2;v=ev(P,m)
  if not v:return I(m)
  if a*v>0:l=m
  else:h=m
 return I(l,h)
def QR(a,b):
 rt=(a*a-4*b).sqrt()
 return (a-rt)/2,(a+rt)/2
def clean(K):
 return all((I.box(a)-I.box(b)).sign()for i,a in enumerate(K)for b in K[i+1:])
def atnode(N,n,ff):return ff(cif(N,n))/ev(cif(N,n),n)
def exact_design(r,QR):
 P=nod([r[j]for j in REST])
 rho=ev(J,S)/ev(J,E)
 BF=lambda f:ev(ip(f),S)-rho*ev(ip(f),E)
 m=[BF([0]*j+[-E,1])for j in range(4)]
 C=sum(P[j]*m[j]for j in range(1,4))
 D=m[2]*C+P[0]*m[1]*m[1]
 a=(m[3]*C+P[0]*m[2]*m[1])/D
 b=(P[0]*(m[2]*m[2]-m[1]*m[3]))/D
 x,y=QR(a,b)
 T=mul([-E,1],[b,-a,1])
 f1=[0]+T
 f2=add(sc(T,P[0]/b),sc(mul(P,[-E,1]),-1))
 f=add(sc(f2,ev(f1,S)),sc(f1,-ev(f2,S)))
 k=add(ip(f),sc(J,-ev(ip(f),E)/ev(J,E)))
 q=invmul_mod(T,k,P)
 zminus,z=QR(-q[1]/q[2],q[0]/q[2])
 h=add(f,sc(mul(P,[-E,1]),ev(f1,S)))
 odds=[E,x,y,z,Q(3,25),Q(1,3),Q(-1)]
 qN=nod(odds)
 vmass=[atnode(N7,t,nu)for t in r]
 psi=lambda f:sum(vmass[i]*ev(f,r[i])for i in REST)
 u,v,w,g=[psi([0]*j+qN)for j in range(4)]
 dd=u*w-v*v
 a2=(u*g-v*w)/dd
 b2=(v*g-w*w)/dd
 u0,u1=QR(a2,b2)
 return dict(roots=r,P=P,e=E,s=S,x=x,y=y,z=z,zminus=zminus,T=T,f=f,
             h=h,f1s=ev(f1,S),D=D,q=q,qN=qN,ord=odds+[u0,u1],
             vmass=vmass,psie=psi,det2=dd)

def guards():
 r=[bracket(T5,a,b)for a,b in INIT]
 B=exact_design(r,QR); P=B["P"]
 assert clean([0,E,S]+r)
 assert all(v.sign()==1 for v in B["vmass"])
 qe,qs=atnode(N7,E,nu),atnode(N7,S,nu)
 assert qe<0<qs and Q0>0
 assert I.box(B["f1s"]).sign() and ev(B["h"],B["z"]).sign()
 assert (B["x"]-E/2).sign()
 assert B["det2"].sign()==1
 O=B["ord"];C=[0,S,r[2],r[4]]
 assert clean(O+C+[r[i]for i in REST])
 assert all(I.box(ev(P,t)).sign()for t in O)
 assert all(I.box(ev(B["qN"],r[i])).sign()==1 for i in REST)
 N9=nod(O)
 assert all(ev(N9,r[i]).sign() for i in REST)
 oe=atnode(N9,E,B["psie"])
 assert oe.sign() and (qe*oe).sign()
 print('Anchored real guard: x,y,z=',B["x"].show(),B["y"].show(),B["z"].show())
 print('Last two ordinary roots:',O[-2].show(),O[-1].show())
 print('Virtual e0,e1 masses:',float(qe),oe.show(),'; e block determinant sign',(qe*oe).sign())
 return B
if __name__=="__main__":guards()
