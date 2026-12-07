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

def solve(role):
 g=[2*z*I(role[0])%P for z in role];a,b,c,d,e=g
 p=polynomial(g);q=[J(p,x)for x in g]
 assert all(q)
 F=[[1,0,0],[0,1,0],[0,0,1]]
 for k in (3,4):
  lam=lag(g[:3],g[k])
  F.append([lam[i]*q[i]*I(q[k])%P for i in range(3)])
 assert F[3][2] and F[4][2]
 Jmat=[]
 for x in g:
  rr=[]
  for j,y in enumerate(g):
   pol=polynomial([z for k,z in enumerate(g)if j!=k])
   rr.append(J(pol,x)*I(ev(pol,y))%P)
  Jmat.append(rr)
 M=[];rhs=[]
 for typ in (0,1):
  for target in (3,4):
   lam=[-z%P for z in lag(g[:3],g[target])]+[0,0];lam[target]=1
   ls=[[sum(lam[i]*Jmat[i][j]*pow(g[j],typ,P)*F[i][k]for i in range(5))%P for k in range(3)]for j in range(5)]
   mat=[trim([ls[1][2],ls[0][2]])]
   rv=[ls[1][0],(ls[0][0]+ls[1][1])%P,ls[0][1]]
   for j in range(2,5):
    C,B,A=F[j];q=ls[j][2]*I(A)%P
    rv[1]=(rv[1]+q)%P
    mat.append(trim([(ls[j][0]-q*C)%P,(ls[j][1]-q*B)%P]))
   M.append(mat);rhs.append(scale(rv,-1))
 Dn=de(M);N=[]
 for j in range(4):
  N.append(de([[rhs[i]if k==j else M[i][k]for k in range(4)]for i in range(4)]))
 S=[]
 for j in range(3):
  C,B,A=F[j+2]
  S.append(plus(mul(N[j+1],plus(scale(N[0],A),mul([C,B],Dn))),scale(mul([0,1],mul(Dn,Dn)),-1)))
 return Dn,N,S,M,rhs,F
D=(1,-27,225,-825,1485,-1287,429)

for p in (202751,202987):
 P=p
 assert p>429 and all(p%d for d in range(2,isqrt(p)+1))
 roots=[x for x in range(P)if ev(list(D),x)==0]
 assert len(roots)==6 and 0 not in roots and 1 not in roots
 count=0
 for role in permutations(roots,5):
  g=[2*x*I(role[0])%P for x in role]
  assert 0 not in g and len(set(g))==5
  Dn,N,S,M,rhs,F=solve(role)
  assert deg(Dn)==4
  assert tuple(map(deg,S))==(10,10,10)
  assert reduce(gcd,S)==[1]
  assert reduce(gcd,[Dn]+N)==[1]
  count+=1
 assert count==720
 print(f"{p}: {count} roles; 4-column determinant degree 4, three regular inverse-consistency degrees 10/10/10 gcd 1; singular replacement gcd 1.")
