from flint import nmod_mpoly_ctx,nmod_poly,fmpq as F,fmpq_poly
from itertools import permutations
from math import prod
from pathlib import Path
import sys,time
P=23
assert __debug__
C=nmod_mpoly_ctx.get(('u','s','th','r'),P)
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
A=Kx['r']*(-divided_I(2,r))
B=Kx['s']*(r*divided_I(1,s)-divided_I(2,s))
C0=Kx['th']*(divided_J(0,th)-divided_J(2,th))
C1=Kx['v']*((th+1)*divided_J(1,v)-th*divided_J(0,v)-divided_J(2,v))
p_r,p_s,p_th,p_v=premF(r),premF(s),premG(th),premG(v)
def adj(a,b,c,d):
 return [a[1]*d-b[1]*c,b[0]*c-a[0]*d]
ef0,ef1=adj(p_r,p_s,A,B)
eg0,eg1=adj(p_th,p_v,C0,C1)
def evalL(a):return ef0*a[0]+ef1*a[1]
Fgate=ef0*eg1-ef1*eg0

YY=[o,-o];Ym=[th,-o];W=p_mul(YY,Ym)
W1=p_mul(W,W)
W2=p_mul(W,[n*yy-(2*n-d),2*n-d])
def backward(W):
 return [sum(c/(i+1) for i,c in enumerate(W))]+[-c/(i+1) for i,c in enumerate(W)]
J1,J2=backward(W1),backward(W2)
Ggate=evalL(prem(J1))*at(J2,th)-evalL(prem(J2))*at(J1,th)


def stripD(p):
 while not p.is_zero():
  A,B=divmod(p,R4)
  if B:return p
  p=A
 return p
def res(p):
 p=stripD(p)
 for j,(d,G) in enumerate(relations):
    p=p.resultant(G,j)

    assert not p.is_zero()
    p=stripD(p)
    p=reduce(p,0,j+1)[0]
 t=p.to_dict()
 assert all(q[:3]==(0,)*3 for q in t)
 return nmod_poly([t.get((0,)*3+(k,),0) for k in range(p.degrees()[3]+1)],P)

sys.path.insert(0,str(Path(__file__).resolve().parent.parent/
                      "erk11-low-carrier-third-clean-closure"))
from mixed_projection import FACTORS
f=next(f for f,m in FACTORS if f.degree()==768)
p=nmod_poly([int(v) for v in f.numer()],23)
guard=nmod_poly([1,-14,56,-84,42],23)
assert p.degree()==768 and p.gcd(guard).degree()==0
q=res(Ggate.p)
assert q.degree()==1104 and (q%p).degree()==767
print("Literal prefix atom: mod-23 norm degree 1104; nonzero remainder degree 767 "
      "after retaining the full degree-768 factor and live R4 guard.")
if "--collisions" in sys.argv:
    LW=evalL(prem(W1));LXW=evalL(prem([z]+W1))
    cases=[
        ("keep LW live",LW,912,766),
        ("clean hull",sum(h*LXW**i*LW**(7-i) for i,h in enumerate(H7)),6504,767),
        ("known row-12 carrier clock",d*LXW-(d-n*yy)*LW,1008,767),
        ("virtual roots",sum(h*LXW**i*LW**(2-i) for i,h in enumerate(Q)),1896,767)]
    for msg,E,ndeg,rdeg in cases:
        q=res(E.p)
        assert q.degree()==ndeg and (q%p).degree()==rdeg
        print(f"Internal-clock guard {msg}: norm {ndeg}, nonzero remainder {rdeg}.")
print("All remaining all-active quadratic five-carrier widths are excluded.")
