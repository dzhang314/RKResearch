"""Literal determinant multiplicity checks, including singular and nontransverse fibres."""
from fractions import Fraction as F
from math import factorial
from random import Random
from hashlib import sha256
r=Random(3812097)
def product(a,b):
 c=[0]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  for j,y in enumerate(b):c[i+j]+=x*y
 return c
def gen(n,roots):
 assert n>=len(roots)
 a=[r.randint(-3,3)for _ in range(n+1-len(roots))];a[-1]=r.choice([-2,-1,1,2])
 for s in roots:a=product(a,[-s,1])
 return a
def pad(a,n):return a+[0]*(n+1-len(a))
def det(A):
 A=[v[:] for v in A];d=sg=1
 for k in range(len(A)-1):
  if not A[k][k]:
   j=next((j for j in range(k+1,len(A))if A[j][k]),None)
   if j is None:return 0
   A[k],A[j]=A[j],A[k];sg=-sg
  for i in range(k+1,len(A)):
   for j in range(k+1,len(A)):
    num=A[k][k]*A[i][j]-A[i][k]*A[k][j];q,l=divmod(num,d);assert l==0
    A[i][j]=q
   A[i][k]=0
  d=A[k][k]
 return sg*A[-1][-1]
def syl(f,g,m,n):
 return [[g[i-j]if j<m and 0<=i-j<=n else f[i-(j-m)]if j>=m and 0<=i-(j-m)<=m else 0 for j in range(m+n)]for i in range(m+n)]
def at(a,x):return sum(c*x**i for i,c in enumerate(a))
def unpack(values):
 p=[F(0)]*len(values);b=[1];v=values
 for k in range(len(values)):
  for j,w in enumerate(b):p[j]+=F(v[0]*w,factorial(k))
  v=[y-x for x,y in zip(v,v[1:])];b=product(b,[-k,1])
 while p and not p[-1]:p.pop()
 assert all(c.denominator==1 for c in p)
 return list(map(int,p))
def order(a,x):
 k=0
 while a and at(a,x)==0:
  k+=1;a=[i*c for i,c in enumerate(a)][1:]
 return k
record=[];singular=drops=extra=exact=multi=0
for k in range(120):
 m,n=[(2,3),(3,4),(3,9)][k%3]
 x=r.randrange(-4,4);a,b=(r.sample(range(-4,6),r.randrange(m+1))for _ in range(2))
 forced=k%17==0
 if forced:a=[1];b=[1]
 arrays=[]
 for side,d in enumerate((m,n)):
  p0=gen(r.randint(len(a),d),a);p1=gen(r.randint(len(b),d),b)
  if side==0:dd=[len(p0)<=d,len(p1)<=d]
  else:drops+=sum(dd[i] and len(z)<=d for i,z in enumerate((p0,p1)))
  arrays.append(tuple(pad(z,d) for z in (p0,p1,gen(d,[1]if forced else []))))
 def mat(t):
  z=t-x;f,h=([c+z*(e-c)+z*(z-1)*j for c,e,j in zip(*s)]for s in arrays)
  return syl(f,h,m,n)
 p=unpack([det(mat(i))for i in range(2*(m+n)+1)])
 for t in range(-4,1):assert at(p,t)==det(mat(t))
 if not p:singular+=1
 else:
  for t,roots in ((x,a),(x+1,b)):
   d=order(p,t);assert d>=len(roots)
   extra+=int(d>len(roots));exact+=int(d==len(roots));multi+=int(len(roots)>=2)
   for y in roots:
    A=mat(t);assert all(sum(y**i*A[i][j] for i in range(m+n))==0 for j in range(m+n))
  assert order(p,x)+order(p,x+1)<=len(p)-1
 if forced:assert not p
 record.append((m,n,x,a,b,p))
print('120 literal padded polynomial matrices (5, 7 or 12 rows);',singular,'identically singular,',drops,'simultaneous leading drops.')
print(exact,'exact and',extra,'strict distinct-root debits on nonzero determinants, including',multi,'multivalue fibres.')
print('Original integer Newton reconstructions and independent finite checks:',sha256(repr(record).encode()).hexdigest())
