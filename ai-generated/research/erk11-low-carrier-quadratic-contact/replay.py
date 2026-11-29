from flint import fmpq_mpoly_ctx,fmpq as F,fmpq_poly
from itertools import permutations
from math import prod
from pathlib import Path
import sys
assert __debug__
C=fmpq_mpoly_ctx.get(('u','s','th','r'))
u0,s0,th0,r0=C.gens()
z0=C.from_dict({});o0=C.from_dict({(0,)*4:1})
def poly4(x):return 42*x**4-84*x**3+56*x*x-14*x+1
def poly5(x):return 132*x**5-330*x**4+300*x**3-120*x*x+20*x-1
R4,R5=poly4(r0),poly5(r0)
D=132*R4
J0=[-R5-R4,20*R4+14*R5,-120*R4-56*R5,300*R4+84*R5,-330*R4-42*R5,D]
def divlin(a,x):
 q=[0]*(len(a)-1)
 q[-1]=a[-1]
 for i in range(len(q)-2,-1,-1):q[i]=a[i+1]+x*q[i+1]
 return q
def at(a,x):
 h=0
 for y in a[::-1]:h=h*x+y
 return h
L=divlin(J0,r0);M=divlin(L,th0);N=divlin(M,s0)
assert J0[0]+r0*L[0]==z0
relations=[(2,at(N,u0)),(3,at(M,s0)),(4,at(L,th0))]
def cf(f,i,k):
 ar={}
 for q,w in f.to_dict().items():
   if q[i]==k:ar[q[:i]+(0,)+q[i+1:]]=w
 return C.from_dict(ar)
powers=[o0,D]
def power(e):
 while len(powers)<=e:powers.append(powers[-1]*D)
 return powers[e]
def reduce(p,e=0,lo=0):
 if p.is_zero():return p,0
 for j,(n,G) in enumerate(relations):
    if j<lo:continue
    x=C.gens()[j]
    while not p.is_zero() and (k:=p.degrees()[j])>=n:
        p=D*p-cf(p,j,k)*x**(k-n)*G
        e+=1
    if p.is_zero():return p,0
 while e>0:
    q,rem=divmod(p,D)
    if not rem:p=q;e-=1
    else:break
 return p,e
def scalar(a):
 return C.from_dict({(0,)*4:a})
class E:
 __slots__=('p','e')
 def __init__(self,p=0,e=0):
    if isinstance(p,E):self.p,self.e=p.p,p.e
    else:self.p,self.e=reduce(p if hasattr(p,'to_dict') else scalar(p),e)
 def __neg__(self):return E(-self.p,self.e)
 def __add__(self,b):
    b=E(b);e=max(self.e,b.e)
    return E(self.p*power(e-self.e)+b.p*power(e-b.e),e)
 __radd__=__add__
 def __sub__(self,b):return self+-E(b)
 def __rsub__(self,b):return E(b)+-self
 def __mul__(self,b):
    b=E(b)
    return E(self.p*b.p,self.e+b.e)
 __rmul__=__mul__
 def __truediv__(self,c):return E(self.p/c,self.e)
 def __pow__(self,k):
    if not k:return E(1)
    if k%2:return self*self**(k-1)
    return (self*self)**(k//2)
 def __repr__(self):return str(self.p)+' / D^'+str(self.e)
u,s,th,r=map(E,[u0,s0,th0,r0])
z,o=E(0),E(1)
v=-E(J0[4],1)-r-th-s-u
J=list(map(E,J0))
def det(M):
 return sum(((-1)**sum(i>j for k,i in enumerate(p) for j in p[k+1:])*
      prod(row[i] for row,i in zip(M,p)) for p in permutations(range(len(M)))),z)
def p_mul(a,b):
 c=[z]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
    for j,y in enumerate(b):
      c[i+j]=c[i+j]+x*y
 return c
H7=p_mul([z,-o,o],J)
K=[sum(H7[k]/(k-j) for k in range(j+1,8)) for j in range(7)]
yy=1-th
a=6*r*r-16*r+12;d=a-6*yy*yy;n=2*a+6*yy*(2*r-3)
q2=12*(2*r+2*yy-3)
Q=[q2+3*d-n*yy,-2*q2-3*d,q2]
def prem(a):
 a=list(a)+[z]*(6-len(a))
 for k in range(5,1,-1):
    y=a[k]
    a=[q2*w for w in a]
    for i in range(3):a[k-2+i]=a[k-2+i]-y*Q[i]
 return a[:2]
def divided_I(k,x):
 return sum(q*x**(i+k)/(i+k+1) for i,q in enumerate(Q))
def divided_J(k,x):
 return -sum(q*sum((x**j for j in range(i+k+1)),z)/(i+k+1) for i,q in enumerate(Q))
def premF(x):return prem(divlin(H7[1:],x))
H70=divlin(H7,1)
def premG(x):return prem(divlin(H70,x))

Kx={name:at(K,x) for name,x in [('r',r),('s',s),('u',u),('v',v),('th',th)]}
def stripD(p):
 while not p.is_zero():
  A,B=divmod(p,R4)
  if B:return p
  p=A
 return p
def to_uni(f):
 t=f.to_dict()
 assert all(key[:3]==(0,)*3 for key in t)
 return fmpq_poly([t.get((0,)*3+(k,),0) for k in range(f.degrees()[3]+1)])
def bareiss(M):
  A=[list(row) for row in M];prev=fmpq_poly([1]);sg=1
  for k in range(len(A)-1):
    j=next((j for j in range(k,len(A)) if A[j][k]),None)
    if j is None:return fmpq_poly([])
    if j!=k:A[j],A[k]=A[k],A[j];sg=-sg
    pv=A[k][k]
    for i in range(k+1,len(A)):
      for j in range(k+1,len(A)):
        A[i][j],rem=divmod(pv*A[i][j]-A[i][k]*A[k][j],prev)
        assert not rem
    prev=pv
  return sg*A[-1][-1]
def final(p,G):
  n,m=p.degrees()[2],G.degrees()[2]
  f=[to_uni(cf(p,2,k)) for k in range(n,-1,-1)]
  g=[to_uni(cf(G,2,k)) for k in range(m,-1,-1)]
  q=fmpq_poly([])
  return bareiss([[q]*j+f+[q]*(m-1-j) for j in range(m)] +
                 [[q]*j+g+[q]*(n-1-j) for j in range(n)])
def res(p):
 p=stripD(p)
 for j,(d,G) in enumerate(relations):
    if j==2:return final(p,G)
    p=p.resultant(G,j)
    assert not p.is_zero()
    p=stripD(p)
    p=reduce(p,0,j+1)[0]

# Here v is the inactive physical early clock; u is the last
# nonzero active early clean clock.
T0=at(Q,v)
fr=Kx['r']*(-divided_I(2,r))
fs=Kx['s']*(r*divided_I(1,s)-divided_I(2,s))
gt=Kx['th']*(divided_J(0,th)-divided_J(2,th))
gu=Kx['u']*((th+1)*divided_J(1,u)-th*divided_J(0,u)-divided_J(2,u))
br=-Q[1]-q2*(v+r);bs=-Q[1]-q2*(v+s)
bt=-Q[1]-q2*(v+th);bu=-Q[1]-q2*(v+u)
T1=br*fr-bs*fs
T2=bt*gt-bu*gu
norms=[res(T.p) for T in (T0,T1,T2)]
assert [q.degree() for q in norms]==[204,588,660]
G=fmpq_poly([1,-14,56,-84,42])**15
G=G/G.leading_coefficient()
assert norms[0].gcd(norms[1])==G
assert norms[0].gcd(norms[2])==G
print("Three exact ordered-root projections: degrees 204, 588, 660.")
print("Either one-axis pressure has common factor exactly R4(r)^15 up to scale with the contact projection.")
print("R4(r) is live at every actual Jacobi root, so the real contact branch is empty.")
