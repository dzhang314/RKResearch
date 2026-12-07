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

def rank(rows,n):
 R=[[x%P for x in row]for row in rows];i=0;pivs=[]
 for j in range(n):
  k=next((k for k in range(i,len(R))if R[k][j]),None)
  if k is None:continue
  R[i],R[k]=R[k],R[i];q=I(R[i][j]);R[i]=[x*q%P for x in R[i]]
  for k in range(len(R)):
   if k==i:continue
   a=R[k][j];R[k]=[(x-a*y)%P for x,y in zip(R[k],R[i])]
  pivs.append(j);i+=1
 return i,R,pivs
def constraints(g,degcap):
 out=[]
 for r,m in ((4,0),(4,1),(5,0)):
  p=mul(polynomial(g[:r]),[0]*m+[1])
  d=degcap+1
  vals=[J(p,x)for x in g[:r]]
  for j in range(d,r):
   row=[-q%P for q in lag(g[:d],g[j])]+[0]*(5-d)
   row[j]=1
   row=[row[i]*vals[i]%P if i<r else 0 for i in range(5)]
   out.append(row)
 return out

def modrole(role):
 g=[2*x*I(role[0])%P for x in role]
 C=constraints(g,2)
 C=[C[0],C[1],C[3]]
 # solve for z3,z4,z5 in terms z1=1,z2=x
 RR=[row[2:]+[-row[0]%P,-row[1]%P]for row in C]
 rk,R,pivs=rank(RR,5)
 r1=rank(C,5)[0]
 assert r1==3 and rk==3 and pivs==[0,1,2]
 assert rank(constraints(g,1),5)[0]==5
 z=[[1],[0,1]]+[trim(row[3:5])for row in R[:3]]
 assert all(z)
 Jmat=[]
 for x in g:
  row=[]
  for j,y in enumerate(g):
   pol=polynomial([u for k,u in enumerate(g)if k!=j])
   row.append(J(pol,x)*I(ev(pol,y))%P)
  Jmat.append(row)
 marks=[]
 for k in (0,1):
  for target in (3,4):
   lam=[-q%P for q in lag(g[:3],g[target])]+[0,0];lam[target]=1
   R=[]
   for j in range(5):
    L=reduce(plus,[scale(z[i],lam[i]*Jmat[i][j]*pow(g[j],k,P))for i in range(5)],[])
    R=plus(R,mul(L,reduce(mul,[z[m]for m in range(5)if m!=j],[1])))
   marks.append(R)
 assert tuple(map(deg,marks))==(5,5,5,5)
 assert reduce(gcd,marks)==[1]

D=(1,-27,225,-825,1485,-1287,429)
for p in (202751,202987):
 P=p
 assert p>429 and all(p%d for d in range(2,isqrt(p)+1))
 roots=[x for x in range(P)if ev(list(D),x)==0]
 assert len(roots)==6 and 0 not in roots and 1 not in roots
 for a in roots:
  cardinal=polynomial([x for x in roots if x!=a])
  den=ev(cardinal,a);assert den
  for b in roots:
   if b!=a:assert J(cardinal,b)*I(den)%P
 count=0
 for role in permutations(roots,5):
  g=[2*x*I(role[0])%P for x in role]
  assert len(set(g))==5 and 0 not in g
  p5=polynomial(g)
  assert all(J(p5,x)for x in g)
  modrole(role)
  count+=1
 assert count==720
 print(f"{p}: 30 nonzero integrated cardinal taps; {count} roles with p5 primitive nonzero, double-exception rank 5, single-exception fixed 3-column rank 3; four erased-mark degrees 5/5/5/5, gcd 1.")
