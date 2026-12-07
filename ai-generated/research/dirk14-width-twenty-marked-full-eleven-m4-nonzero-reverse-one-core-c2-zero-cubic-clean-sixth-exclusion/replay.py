from itertools import permutations
from functools import reduce
from math import prod, isqrt
P=202751
def I(x):return pow(x%P,-1,P)
def trim(a):
 a=[x%P for x in a]
 while a and not a[-1]:a.pop()
 return a
def plus(a,b):return trim([(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b)))])
def scale(a,c):return trim([x*c for x in a])
def mul(a,b):
 if not a or not b:return []
 c=[0]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  for j,y in enumerate(b):c[i+j]=(c[i+j]+x*y)%P
 return trim(c)
def polynomial(nodes):
 a=[0,1]
 for q in nodes:a=mul(a,[-q,1])
 return a
def ev(a,x):return reduce(lambda y,z:(y*x+z)%P,a[::-1],0)
def J(a,x):return sum(c*pow(x,j+1,P)*I(j+1) for j,c in enumerate(a))%P
def lag(nodes,x):
 return [prod((x-v)%P for j,v in enumerate(nodes) if j!=i)*I(prod((u-v)%P for j,v in enumerate(nodes) if j!=i))%P for i,u in enumerate(nodes)]
def de(M):
 ans=[]
 for perm in permutations(range(len(M))):
  v=[1];sgn=(-1)**sum(perm[i]>perm[j] for i in range(len(M)) for j in range(i+1,len(M)))
  for i,j in enumerate(perm):v=mul(v,M[i][j])
  ans=plus(ans,scale(v,sgn))
 return ans
def rem(a,b):
 a=trim(a);b=trim(b);ib=I(b[-1])
 while a and len(a)>=len(b):
  d=len(a)-len(b);q=a[-1]*ib%P
  for i,y in enumerate(b):a[d+i]=(a[d+i]-q*y)%P
  a=trim(a)
 return a
def gcd(a,b):
 while b:a,b=b,rem(a,b)
 return scale(a,I(a[-1])) if a else []
def deg(a):return len(a)-1

def divexact(a,b):
 a=trim(a);b=trim(b);q=[0]*max(0,(len(a)-len(b)+1));ib=I(b[-1])
 while a and len(a)>=len(b):
  d=len(a)-len(b);z=a[-1]*ib%P;q[d]=z
  for i,v in enumerate(b):a[d+i]=(a[d+i]-z*v)%P
  a=trim(a)
 assert not a
 return trim(q)
def cross(A,B):
 return [plus(scale(B[k],A[j]),scale(B[j],-A[k])) for j,k in ((1,2),(2,0),(0,1))]

def cert(role):
 g=[2*x*I(role[0])%P for x in role];z=g[:5];e=g[5]
 # scalar degree 6 cardinal at clean e
 c=[]
 for j,y in enumerate(z):
  pol=polynomial([u for k,u in enumerate(g)if k!=j])
  c.append(J(pol,e)*I(ev(pol,y))%P)
 assert all(c)
 Ds=[prod((x-y)%P for j,y in enumerate(z)if i!=j)%P for i,x in enumerate(z)]
 WW=[c[i]*Ds[i]%P for i in range(5)]
 XX=[I(v)for v in WW]
 p=polynomial(z);jp=[J(p,x)for x in z]
 assert all(jp)
 K=[c[i]*jp[i]%P for i in range(5)]
 S=reduce(plus,[scale(reduce(mul,[[z[k],-1]for k in range(5)if k!=j],[1]),K[j])for j in range(5)],[])
 # constant branch check p5 directly
 assert sum(K)%P
 Jmat=[]
 for x in z:
  row=[]
  for j,y in enumerate(z):
   pol=polynomial([u for k,u in enumerate(z)if k!=j])
   row.append(J(pol,x)*I(ev(pol,y))%P)
  Jmat.append(row)
 lam=[-x%P for x in lag(z[:4],z[4])]+[1]
 RR=[]
 for typ in (0,1,2):
  poly=[]
  for i,x in enumerate(z):
   t=reduce(plus,[scale([z[j],-1],Jmat[i][j]*pow(z[j],typ,P)*XX[j])for j in range(5)],[])
   poly=plus(poly,mul(scale(t,lam[i]*WW[i]),reduce(mul,[[z[k],-1]for k in range(5)if k!=i],[1])))
  RR.append(poly)
 return deg(S),tuple(map(deg,RR)),deg(reduce(gcd,[S]+RR))
D=(1,-27,225,-825,1485,-1287,429)

for p in (202751,202987):
 P=p
 assert p>429 and all(p%d for d in range(2,isqrt(p)+1))
 roots=[x for x in range(P)if ev(list(D),x)==0]
 assert len(roots)==6 and 0 not in roots and 1 not in roots
 count=0
 for role in permutations(roots):
  assert cert(role)==(4,(5,5,5),0)
  count+=1
 assert count==720
 print(f"{p}: {count} ordered six-grid roles; nonzero clean cardinal and constant branch guards; linear-numerator branch degrees 4,5,5,5, gcd 1.")
