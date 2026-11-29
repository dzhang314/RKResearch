"""Physical rank and nonvanishing certificates using rigorous dyadic pivot elimination."""
from certify import run,Q,I,U
from circuit import circuit
from trees import catalog
from math import prod
def dot(a,b):return sum((x*y for x,y in zip(a,b)),Q(0))
def profiles(A,n):
 T,S=catalog(n);J=[];R=[]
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
def cert():
 xs=run();v,stuff=circuit(xs,Q,True);A,bs,th,ls,edge,free,beta,scalar,sites=stuff
 assert all((x-y).nonzero()for i,x in enumerate(sites)for y in sites[:i]) and all(x.nonzero()for x in scalar)
 assert all(v.nonzero()for v in ls[1:]) and all(k.nonzero()for k in [edge[0],free,th[-1],beta])
 T,S,R=profiles(A,7);short=[i for i,k in enumerate(S)if k<=5];sel=rank([R[i]for i in short],8,short)
 chosen=sel+[36,25,27];ids=rank([[R[i][j]for i in chosen]for j in range(13)],11,list(range(13)))
 flat=[i for i,t in enumerate(T)if all(S[j]<=5 for j in t)];f13=rank([R[i]for i in flat],13,flat)
 print('eight-stage degree-five injective tests',sel,'and the three size-six source tests are independent on these eleven early physical coordinates (0-based):',ids)
 print('first thirteen flat size-seven rank 13:',f13,'all seven physical leakages and eight scalar first masses nonzero; strict reverse and earliest-donor pivots separated.')
 return A,bs,th
if __name__=='__main__':cert()
