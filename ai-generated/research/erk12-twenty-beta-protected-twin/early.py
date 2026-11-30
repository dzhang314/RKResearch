"""Exact positive-twin low entrance, independent of the old 17/11 seed."""
from fractions import Fraction as Fr
from math import prod
from collections import defaultdict
import sympy as s
X=s.Symbol('X')
q=s.Rational
def ell(P):return sum(c/s.Integer((int(j[0])+1)*(int(j[0])+2))for j,c in s.Poly(P,X).terms())
def nod(roots):return s.prod(X-v for v in roots).expand()
def evalp(p,x):return s.sympify(p).subs(X,x)
def integ(p):
 I=s.integrate(p,X);return I-I.subs(X,0)
def cardinal(S,b):
 return [integ(nod([y for j,y in enumerate(S)if j!=i])/prod(x-y for j,y in enumerate(S)if j!=i)).subs(X,b) for i,x in enumerate(S)]
def reference():
 # Legendre-like exact degree-5 monic for X(1-X), then prescribed Radau at 0.
 M=s.Matrix(5,5,lambda i,j:ell(X**(i+j+1)))
 P=X**5+sum(X**j*v for j,v in enumerate(M.inv()*s.Matrix([-ell(X**(i+6))for i in range(5)])))
 R=X*P
 assert all(ell(R*X**j)==0 for j in range(5))
 return R.expand()
R=reference()
def head(e=q(1,3),a=q(1,5),b=q(2,5),r=q(4,5)):
 c=b/(2*(3*b*b-3*b+1))
 t=cardinal([0,b,c,1],1)
 v=b*b/(2*a);u=-t[1]*v/t[2];w=(c*c/2-a*u)/b
 O=[[],[a],[b-v,v],[c-u-w,u,w]]
 j=cardinal([0,b,c],1)
 t5=[j[0],0,j[1],j[2]]
 m=[t[0],0,*t[1:]]
 t6=[2*y-x for x,y in zip(t5+[0],m,strict=True)]
 j=cardinal([0,b,c],r)
 return [[e*x for x in row]for row in O+[t5,t6,m+[0],[j[0],0,j[1],j[2],0,0,0]]]
def leaves(T,k):
 if k==0:return tuple(sorted(T+((),)))
 ch=list(T)
 for i,t in enumerate(ch):
  n=size(t)
  if k<=n:return tuple(sorted(ch[:i]+[leaves(t,k-1)]+ch[i+1:]))
  k-=n
 raise IndexError
def size(t):return 1+sum(map(size,t))
def catalog(n):
 S=[()];layer=[()]
 for k in range(1,n):
  layer=sorted({leaves(t,i)for t in layer for i in range(k)})
  S+=layer
 return S
def tree_rows(A,T):
 F={}
 for t in T:
  F[t]=[prod((size(ch)*sum(a*b for a,b in zip(row,F[ch]))for ch in t),start=q(1))for row in A]
 return F
def chart(e,x,y):
 low=[e,x,y]
 U=[integ(X*(X-e)*(X-x)*X**j)for j in range(2)]
 vals=s.Matrix(2,3,lambda j,k:(-((x-y)/(x-e)) if k==0 else -((y-e)/(x-e)) if k==1 else 1)*U[j].subs(X,low[k])/R.subs(X,low[k]))
 ns=vals.nullspace()
 assert len(ns)==1 and all(ns[0]),ns
 F=s.interpolate(list(zip(low,ns[0])),X).expand()
 F=F/s.Poly(F,X).LC()
 assert s.degree(F,X)==2
 W=integ(nod([0,e,x,y]))
 L=s.interpolate([(v,F.subs(X,v)*W.subs(X,v)/R.subs(X,v))for v in [e,x]],X)
 C,Z=s.div((F*W-R*L).expand(),nod([0,e,x,y]),X)
 assert Z==0 and s.degree(C,X)==3
 return F.expand(),s.Poly(C,X).monic().as_expr(),W,L

if __name__=='__main__':
 print('Radau',R)
 for e,x,y in [(q(1,3),q(1,2),q(3,4)),(q(1,3),q(2,5),q(4,5)),(q(2,7),q(3,7),q(4,7)),(q(1,3),q(7,8),q(1,4)),(q(1,3),q(5,7),q(1,2))]:
  try:F,C,W,L=chart(e,x,y)
  except AssertionError:continue
  assert s.gcd(F,R)==1
  print((e,x,y),'F',F,'C',C)
  print('roots',s.nroots(C),'F roots',s.nroots(F))
  print('reference',s.nroots(R))
