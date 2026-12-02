"""Conjugation-free cardinal evaluation at singleton and quadratic pair groups."""
from itertools import combinations
def matrices(F,rho,pairs,modes,n,hk=None,known=None):
 one=F(1);zero=F(0);phi=[(0,0),(1,0),(2,0),(0,1)];ij=list(combinations(range(4),2))
 def m2(f,g,s,pp):
  a,b=f;c,d=g;return (a*c-pp*b*d,a*d+b*c+s*b*d)
 def solve(M,B):
  n=len(M);a=[row[:]+b[:]for row,b in zip(M,B)];assert len(M[0])==n
  for j in range(n):
   k=next(k for k in range(j,n)if a[k][j]);a[k],a[j]=a[j],a[k];v=one/a[j][j];a[j]=[x*v for x in a[j]]
   for k in range(n):
    if j!=k and a[k][j]:
     t=a[k][j];a[k]=[x-t*y for x,y in zip(a[k],a[j])]
  return [r[n:]for r in a]
 def wedge(x,t):
  vv=[x[i]*t[j]-x[j]*t[i]for i,j in ij];return [vv[5],-vv[4],vv[3],vv[2],-vv[1],vv[0]]
 def add2(a,b):return tuple(x+y for x,y in zip(a,b))
 def sub2(a,b):return tuple(x-y for x,y in zip(a,b))
 def wedge2(x,t,s,pp):
  vv=[sub2(m2(x[i],t[j],s,pp),m2(x[j],t[i],s,pp))for i,j in ij];neg=lambda v:tuple(-x for x in v)
  return [vv[5],neg(vv[4]),vv[3],vv[2],neg(vv[1]),vv[0]]
 EX=[];forAt=[]
 for group in pairs:
  if len(group)==2:
   h,e=group;ev=lambda k:(h**k[0] if k[0] else one)*(e**k[1] if k[1] else one);EX.append([ev(k)for k in modes]);forAt.append([ev(k)for k in phi])
  else:
   s,pp,a,b=group
   H,E=[(one,zero)],[(one,zero)]
   for _ in range(4):H.append(m2(H[-1],(zero,one),s,pp))
   for _ in range(2):E.append(m2(E[-1],(a,b),s,pp))
   ev=lambda k:m2(H[k[0]],E[k[1]],s,pp);loc=[ev(k)for k in modes]
   EX.extend(list(map(list,zip(*loc))));forAt.append([ev(k)for k in phi])
 A=list(map(list,zip(*EX)));n0=len(EX);assert n0 in (6,8)
 pay=[[rho(n,i+k)if j+t==0 else zero for i,j in phi]for k,t in modes]
 tt=solve(A[:n0],pay[:n0]) if known is None else known;
 if hk:hk(A[:n0],pay[:n0],tt)
 rows=[];j=0
 for g,V in zip(pairs,forAt):
  if len(g)==2:
   rows.append(wedge(V,tt[j]));j+=1
  else:
   s,pp,_,_=g;tl=[(b-s*a,a)for a,b in zip(tt[j],tt[j+1])];two=wedge2(V,tl,s,pp);rows.extend(list(map(list,zip(*two))));j+=2
 if len(modes)>n0:
  rest=[pay[n0][i]-sum((a*r[i]for a,r in zip(A[n0],tt)),zero)for i in range(4)]
  rows.extend([wedge(rest,[F(int(k==j))for j in range(4)])for k in range(4)])
 return rows,solve
