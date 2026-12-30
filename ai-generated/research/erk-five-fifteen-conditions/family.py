"""Exact rational tableau construction for the fifteen-condition family."""
from fractions import Fraction as Q
def poly_mul(P,x):
 o=[Q(0)]*(len(P)+1)
 for i,v in enumerate(P):o[i]-=x*v;o[i+1]+=v
 return o
def construct(a):
 z=(Q(3,5)-a)/(1-2*a);x=2*a/3
 c=[Q(0),x,a,z,Q(1)];nodes=[c[i]for i in (0,2,3,4)]
 if len(set(nodes))!=4:return
 b=[]
 for v in nodes:
  P=[Q(1)];den=Q(1)
  for u in nodes:
   if u==v:continue
   P=poly_mul(P,u);den*=v-u
  b.append(sum(p/(j+1)for j,p in enumerate(P))/den)
 b.insert(1,Q(0))
 if b[4]==0:return
 A=[[Q(0)]*5 for _ in range(5)]
 A[1][0]=x;A[2][1]=a*a/(2*x);A[2][0]=a-A[2][1]
 def solve(x,y,u,v):return ((u*y-v)/(x*(y-x)),(v-u*x)/(y*(y-x)))
 A[3][1],A[3][2]=solve(x,a,z*z/2,z**3/3)
 A[3][0]=z-A[3][1]-A[3][2]
 A[4][1]=-(b[2]*A[2][1]+b[3]*A[3][1])/b[4]
 A[4][2],A[4][3]=solve(a,z,Q(1,2)-A[4][1]*x,Q(1,3)-A[4][1]*x*x)
 A[4][0]=1-sum(A[4][1:])
 return A,b
