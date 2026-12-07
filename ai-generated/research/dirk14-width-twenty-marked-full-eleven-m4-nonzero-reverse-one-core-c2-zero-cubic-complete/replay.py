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

from math import factorial
def detpoly(M):
 n=len(M);M=[[a[:]for a in row]for row in M]
 sign=1;prev=[1]
 for k in range(n-1):
  pivot=next((i for i in range(k,n)if M[i][k]),None)
  if pivot is None:return []
  if pivot!=k:M[k],M[pivot]=M[pivot],M[k];sign=-sign
  v=M[k][k]
  for i in range(k+1,n):
   for j in range(k+1,n):
    a=plus(mul(M[i][j],v),scale(mul(M[i][k],M[k][j]),-1))
    M[i][j]=divexact(a,prev)
   M[i][k]=[]
  prev=v
 return scale(M[-1][-1],sign)
def divrem(a,b):
 a=trim(a);b=trim(b);out=[0]*max(0,len(a)-len(b)+1);ib=I(b[-1])
 while a and len(a)>=len(b):
  d=len(a)-len(b);z=a[-1]*ib%P;out[d]=z
  for i,v in enumerate(b):a[d+i]=(a[d+i]-z*v)%P
  a=trim(a)
 return trim(out),a
def invmod(a,m):
 r0,r1=m,rem(a,m);s0,s1=[],[1]
 while r1:
  q,r2=divrem(r0,r1)
  s0,s1=s1,plus(s0,scale(mul(q,s1),-1))
  r0,r1=r1,r2
 assert deg(r0)==0
 return rem(scale(s0,I(r0[0])),m)
def cert(e,gs):
 g=gs+[e]
 vv=[1]
 for x in gs:vv=mul(vv,[-x,1])
 assert len(vv)==6
 H1=[];H2=[]
 for i,c in enumerate(vv):
  H1.append(scale(reduce(mul,[[1,-j]for j in range(i+2,7)],[1]),c*factorial(i+1)))
  H2.append(scale(reduce(mul,[[1,-j]for j in range(i+3,8)],[1]),c*factorial(i+2)))
 # fixed degree-five Sylvester determinant in A
 S=[]
 for a in (H1,H2):
  for k in range(5):S.append([[]]*k+a[::-1]+[[]]*(4-k))
 R=detpoly(S);assert deg(R)==20
 for j in range(3,7):
  for k in range(j-2):R=divexact(R,[1,-j])
 assert deg(R)==10
 # Cofactors of high A^2...A^8 columns of eight shifted rows
 rows=[]
 for a in (H1,H2):
  for k in range(4):rows.append([[]]*k+a+[[]]*(3-k))
 high=[row[2:]for row in rows]
 co=[scale(detpoly([row for k,row in enumerate(high)if k!=i]),(-1)**i)for i in range(8)]
 U=reduce(plus,[mul(co[i],rows[i][1])for i in range(8)],[])
 V=reduce(plus,[mul(co[i],rows[i][0])for i in range(8)],[])
 assert gcd(R,U)==[1]
 assert all(gcd(R,[1,-j])==[1]for j in range(2,8))
 Abar=rem(scale(mul(V,invmod(U,R)),-1),R)
 mm=[[1]]
 for k in range(1,5):
  mm.append(rem(scale(mul(mul(mm[-1],Abar),invmod([1,-(k+1)],R)),k+1),R))
 rr=[]
 for x in gs:
  card=polynomial([y for y in gs if y!=x]);den=ev(card,x)
  val=reduce(plus,[scale(mm[k-1],c*I(den))for k,c in enumerate(card)if k],[ ])
  rr.append(rem(scale(val,I(x-e)),R))
 Jmat=[]
 for x in g:
  row=[]
  for y in g:
   pol=polynomial([z for z in g if z!=y]);row.append(J(pol,x)*I(ev(pol,y))%P)
  Jmat.append(row)
 aa=[];bb=[]
 for k in (3,4):
  lam=[-v%P for v in lag(gs[:3],gs[k])]+[0,0];lam[k]=1
  aa0=[];bb0=[]
  for i in range(5):
   ww=[1]
   for j in range(5):
    if j!=i:ww=rem(mul(ww,rr[j]),R)
   L=reduce(plus,[scale(rr[j],Jmat[j][i])for j in range(5)],[])
   aa0=rem(plus(aa0,scale(mul(L,ww),lam[i])),R)
   bb0=rem(plus(bb0,scale(ww,lam[i]*Jmat[5][i])),R)
  aa.append(aa0);bb.append(bb0)
 H=rem(plus(mul(aa[0],bb[1]),scale(mul(aa[1],bb[0]),-1)),R)
 assert gcd(R,H)==[1]
 # Resonances B=1/j, j=2...5: moments through j−1 zero, m_j=1.
 for j in (2,3,4,5):
  moments=[[]]*(j-1)+[[1]]
  for k in range(j,7):
   moments.append(scale(mul(moments[-1],[0,1]),(k+1)*I(1-(k+1)*I(j))))
  h1=reduce(plus,[scale(moments[i],c)for i,c in enumerate(vv)],[])
  h2=reduce(plus,[scale(moments[i+1],c)for i,c in enumerate(vv)],[])
  assert (deg(h1),deg(h2))==(6-j,7-j) and gcd(h1,h2)==[1]
D=(1,-27,225,-825,1485,-1287,429)
for p in (202751,202987):
 P=p
 assert p>429 and all(p%d for d in range(2,isqrt(p)+1))
 roots=[x for x in range(P)if ev(list(D),x)==0]
 assert len(roots)==6 and 0 not in roots and 1 not in roots
 for e in roots:cert(e,[x for x in roots if x!=e])
 print(f"{p}: 6 terminal-grid roles; resultant full degree 20, exact resonance refund degree 10; guarded linear cofactor recovery and final quadratic compatibility gcd 1; all four resonant hull pairs full degrees and gcd 1.")
