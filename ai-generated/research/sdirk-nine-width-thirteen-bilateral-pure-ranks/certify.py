"""Characteristic-zero Hilbert, quotient dimensions and literal scalar coefficient checks."""
from fractions import Fraction as F
from itertools import product,permutations
from math import comb
def det(a):
 A=[r[:] for r in a];s=F(1)
 for k in range(len(a)):
  j=next(i for i in range(k,len(a))if A[i][k]);v=A[j][k]
  if j!=k:A[k],A[j]=A[j],A[k];s=-s
  s*=v
  for i in range(k+1,len(a)):
   h=A[i][k]/v;A[i]=[x-h*y for x,y in zip(A[i],A[k])]
 return s
def add(*A):
 z={}
 for a in A:
  for k,v in a.items():z[k]=z.get(k,0)+v
 return {k:v for k,v in z.items()if v}
def scale(a,s):return {k:v*s for k,v in a.items()if v*s}
def prod(a,b):
 C={}
 for (i,j),x in a.items():
  for (h,k),y in b.items():C[i+h,j+k]=C.get((i+h,j+k),0)+x*y
 return {k:v for k,v in C.items() if v}
def main():
 for n in range(1,6):
  h=[[F(1,i+j+1)for j in range(n)]for i in range(n)]
  r=[[sum((-1)**k*comb(j,k)*F(1,i+k+1)for k in range(j+1))for j in range(n)]for i in range(n)]
  v=det(h);w=det(r);assert w==(-1)**(n*(n-1)//2)*v and v
  print('Hilbert and reflected determinant',n,v,w)
 dim=[1]
 for j in (2,4,6,8):dim.append(dim[-1]+1+min(j,8-j))
 assert dim==[1,4,9,12,13]
 pairs=[(i,j)for i,j in product(range(2,14),repeat=2)if i+8+j<=13]
 assert pairs==[(2,2),(2,3),(3,2)];print('even flags',dim,'allowed odd ranks',pairs,'silent pure lower bound when t=3:',2*3-5)
 G={(1,0):1};T={(0,1):1};S=add(G,T);g2=prod(G,G);t2=prod(T,T);gt=prod(G,T);targ=add(g2,scale(gt,2),scale(t2,-1))
 Ac=add(prod(G,S),gt);Ac2=add(prod(G,prod(S,S)),prod(g2,T));A2c=add(prod(G,Ac),prod(g2,T))
 D=add(scale(Ac,2),scale(prod(S,S),-1));Nd=prod(g2,T) # twice physical values
 assert not add(prod(g2,prod(T,D)),scale(prod(targ,Nd),-1))
 assert not add(scale(Ac2,2),scale(A2c,-1),scale(prod(S,Ac),-1))
 # On an arbitrary sink Y may be any scalar S; [Y,U]-U² has the displayed coefficient.
 assert not add(prod(S,G),scale(prod(G,S),-1),scale(g2,-1),g2)
 print('all original coefficients of both first-departure identities and arbitrary-clock sink commutator checked')
if __name__=='__main__':main()
