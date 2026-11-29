from nine import circuit
from certify import run,Q,U
from trees import catalog
from math import prod
def dot(a,b):return sum((x*y for x,y in zip(a,b)),Q(0))
def profiles(A,n):
 T,S=catalog(n);R=[];J=[]
 for t,k in zip(T,S):
  v=[prod((J[j][i]for j in t),start=Q(1))for i in range(len(A))];R.append(v)
  J.append([Q(k)*dot(r,v)for r in A]if k<n else [])
 return T,S,R
def low(x):return min(abs(x.lo),abs(x.hi))if x.nonzero()else 0
def rank(rows,n,ids):
 B=[r[:n]for r in rows];ix=list(ids);sel=[]
 for j in range(n):
  k=max(range(j,len(B)),key=lambda i:low(B[i][j]))
  assert B[k][j].nonzero(),('unseparated pivot',j)
  B[j],B[k]=B[k],B[j];ix[j],ix[k]=ix[k],ix[j];sel.append(ix[j])
  for i in range(j+1,len(B)):
   a=B[i][j]/B[j][j]
   for h in range(j+1,n):B[i][h]=B[i][h]-a*B[j][h]
 return sel
def guard():
 xs=run();out,st=circuit(xs,Q,True);A,b,th,sg,sites,L,p,co,pp=st
 assert pp.nonzero() and all((s-xs[1]).nonzero()for s in sites) and all((t-s).nonzero()for i,s in enumerate(sites)for t in sites[:i])
 idx=[0,6,7,8,9,10,11,12,13]
 assert all(q[j].nonzero()for q in b[:3]for j in idx)
 for k in range(3):
  obs=[b[k][i]*(Q(1)-s)-Q(k+2)*b[k+1][i]for i,s in zip(idx,sites)]
  assert all(z.nonzero()for z in obs)
 T,S,R=profiles(A,8);ids5=[i for i,k in enumerate(S)if k<=5];ids6=[i for i,k in enumerate(S)if k<=6]
 flats=[i for i,t in enumerate(T)if S[i]<=7 and all(S[j]<=5 for j in t)]
 for n,ids in [(8,ids5),(11,ids6),(13,flats),(14,list(range(len(T))))]:
  print('certified actual physical rank',n,'on tree IDs',rank([R[i]for i in ids],n,ids))
 print('all ninth-site masses, all three adjacent defects on active coordinates, no pole/live-node collision, and every direct donor solve pivot certified.')
 return st
if __name__=='__main__':guard()
