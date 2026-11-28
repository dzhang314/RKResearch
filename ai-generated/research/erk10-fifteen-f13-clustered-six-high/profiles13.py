"""Finite linear algebra and the exact six short-word reads."""
from itertools import permutations
p=13
V=[3,4,7,10,11]
W={0:3,1:3,3:7,4:8,7:4,10:8,11:7}
class Scalar:
 def inv(self,x): return 0 if x%p==0 else pow(x%p,-1,p)
 def dot(self,a,b): return sum(x*y for x,y in zip(a,b))%p
 def solveUni(self,A,b):
  R=affine(A,b,len(A[0]))
  assert R is not None and not R[1]
  return R[0]
F=Scalar()
I=F.inv

def affine(A,T,n):
 A=[[x%p for x in r]+[b%p]for r,b in zip(A,T)]
 pivot=[]
 for j in range(n):
  i=len(pivot)
  k=next((k for k in range(i,len(A))if A[k][j]),None)
  if k is None:continue
  A[i],A[k]=A[k],A[i];a=I(A[i][j]);A[i]=[x*a%p for x in A[i]]
  for k in range(len(A)):
   if k==i:continue
   a=A[k][j]
   if a:A[k]=[(x-a*y)%p for x,y in zip(A[k],A[i])]
  pivot.append(j)
 if any(row[-1]for row in A[len(pivot):]):return None
 x=[0]*n
 for i,j in enumerate(pivot):x[j]=A[i][-1]
 ker=[]
 for k in range(n):
  if k in pivot:continue
  r=[0]*n;r[k]=1
  for i,j in enumerate(pivot):r[j]=-A[i][k]%p
  ker.append(r)
 return x,ker

def quad(a,b,c,u,v,w):
 # Return the three-point evaluation function as coefficients.
 L=F.solveUni([[1,x,x*x]for x in (a,b,c)],[u,v,w])
 return lambda x:F.dot(L,[1,x,x*x])

def get_options(A,T,n):
 r=affine(A,T,n)
 if r is None:return []
 x,ker=r
 return range(p)if any(v[-1]for v in ker)else [x[-1]]

def open_available():
 for a,b,c in permutations(V,3):
  for k in range(p):
   da,db=(k*(b-a))%p,(a+2*k*(b-a))%p
   if not db:continue
   qa,qb=-a*a*I(2)%p,-a*b*b*I(2*db)%p
   ga,gb=2*a*I(3)%p,(a*(b*b*I(2)+qb)-b**3*I(3))*I(qb)%p
   gall=lambda y:(ga+(gb-ga)*(y-a)*I(b-a))%p
   ha,hb=0,(a*da)%p
   ka,kb=a*a*I(2)%p,(a*a*(b*b*I(2)+qb)-b**4*I(4))*I(qb)%p
   for qc in get_options([[a,b,-1],[a*a,b*b,-gall(c)],[qa,qb,-k*(c-a)]],
                        [c*c*I(2),c**3*I(3),0],3):
    if not qc:continue
    bc=F.solveUni([[a,b],[a*a,b*b]],[c*c*I(2)+qc,c**3*I(3)+gall(c)*qc])
    assert F.dot(bc,[qa,qb])==k*(c-a)*qc%p
    kc=(F.dot(bc,[a**3,b**3])-c**4*I(4))*I(qc)%p
    hc=F.dot(bc,[a*qa,b*qb])*I(qc)%p
    G3=quad(a,b,c,ka,kb,kc);H3=quad(a,b,c,ha,hb,hc)
    yield [0,a,b,c],[0,qa,qb,qc],gall,lambda y:k*(y-a)%p,G3,H3

def model(y,q):return [1,y,y*y%p,y**3%p,q,y*q%p]
def rhs(y,q,G,H,G3,H3):
 return [y,(y*y*I(2)+q)%p,(y**3*I(3)+G(y)*q)%p,(y**4*I(4)+G3(y)*q)%p,H(y)*q%p,H3(y)*q%p]
