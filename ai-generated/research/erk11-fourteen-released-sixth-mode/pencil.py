from field import *
from itertools import combinations
def null(M):
 p=ech(M);n=len(M[0]);ans=[]
 for l in range(n):
  if l in p:continue
  w=[N(0)]*n;w[l]=N(1)
  for j in sorted(p,reverse=True):w[j]=-dot(p[j][j+1:],w[j+1:])
  assert all(not dot(v,w)for v in M);ans.append(w)
 return ans
def gated(par):
 A,sites,qs,L=setup(par);R=calc(A,7)
 flat=[i for i in range(len(R))if all(S[j]<=4 for j in T[i])]
 rr=[i for i in range(len(R))if max([S[j]for j in T[i]]+[0])==5]
 nu=null([R[i]for i in flat]);return [[dot(R[i],v)for v in nu]for i in rr],nu
def gcdpoly(a,b):
 def trim(u):
  while u and not u[-1]:u.pop()
  return u
 a,b=trim(a),trim(b)
 while b:
  while len(a)>=len(b):
   u=a[-1]/b[-1]; k=len(a)-len(b)
   for j,y in enumerate(b):a[j+k]-=u*y
   trim(a)
  a,b=b,a
 return [v/a[-1]for v in a]if a else []
if __name__=='__main__':
 M,nu=gated(N(0));N1,nu1=gated(N(1));assert nu==nu1
 D=[[x-y for x,y in zip(a,b)]for a,b in zip(N1,M)]
 print('nu',len(nu),nu[:1]);print('pencil raw',[(v,x)for v,x in zip(M[:3],D[:3])])
 G=[];det=lambda a,b:a[0]*b[1]-a[1]*b[0]
 for i,j in combinations(range(len(M)),2):
  h=[det(M[i],M[j]),det(M[i],D[j])+det(D[i],M[j]),det(D[i],D[j])]
  G=gcdpoly(G,h)
 assert G==[N(Q(178891,7382454017621760)),N(Q(-6091633,499354303140)),N(1)];print("monic gcd:",G)
