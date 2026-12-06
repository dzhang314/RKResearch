"""Solve remaining order-ten backward contractions in the Baker chart."""
from reconstruct import *
def complete():
 z=json.load(open('source-decimals.json'));f,c,b,c0,b0,A0,K,R,F0,meta=setup(z);r=f.r;n=len(c)
 v0={j:f.c(near(A0[K[j][0]][K[j][1]]))for j in F0}
 V=solve(f,R,v0)
 def arr(V):
  A=[[f.zero]*i for i in range(n)]
  for k,(i,j)in enumerate(K):A[i][j]=V[k]
  return tuple(map(tuple,A))
 A=arr(V);M=[]
 for k in F0:
  v=dict(v0);v[k]=f.add(v[k],f.one)
  V1=solve(f,R,v);M.append(arr({j:f.sub(a,V[j])for j,a in V1.items()}))
 assert all(not any(x)for U in M for row in U[:11]for x in row)
 def full(A):return tuple(row+(f.zero,)*(n-i)for i,row in enumerate(A))
 def d1(A,sub=True):
  f0=[f.mul(v,x)for v,x in zip(b,c)];J=full(A)
  return tuple(f.sub(f.dot(f0,col),f.scale(f.mul(b[j],f.sub(f.one,f.power(c[j],2))),Q(1,2))if sub else f.zero)for j,col in enumerate(zip(*J)))
 d=d1(A);D1=[d1(U,False)for U in M]
 E=[]
 # Keep this exactly achievable row fixed; then the remaining contractions
 # are linear in the affine chart parameters.
 for i in range(n):
  s={j:U[i]for j,U in enumerate(D1)if any(U[i])}
  if s:E.append((('fixed-d1',i),s,f.zero))
 def dA(U):return tuple(f.dot(d,col)for col in zip(*full(U)))
 W=[dA(U)for U in [A]+M]
 D=G.lcm(*(Q(x).denominator for row in A+(b,)for a in row for x in a))
 def cv(a):return tuple(G.mpz(x*D)for x in a)
 R0=[[(j,cv(a))for j,a in enumerate(row)if any(a)]for row in A];one=(r.one,)*n
 @cache
 def av(t):return tuple(r.sum(r.mul(a,v[j])for j,a in row if any(v[j]))for row in R0 for v in [phi(t)])
 def phi(t):return one if not t else tuple(r.prod(a)for a in zip(*(av(u)for u in t)))
 for t in trees(7):
  v=phi(t);Z=[f.scale(f.dot(a,v),Q(1,D**6))for a in W]
  s={j:x for j,x in enumerate(Z[1:])if any(x)}
  if s:E.append((('backward',str(t)),s,f.neg(Z[0])))
  else:assert Z[0]==f.zero
 print('fixed-row plus contractions',len(E),flush=True)
 P,F1=eliminate(f,E,len(F0));print('additional rank',len(P),'remaining',F1,flush=True)
 J=solve(f,P,{j:f.zero for j in F1})
 vals={i:f.add(v0[i],J[j])for j,i in enumerate(F0)}
 A=arr(solve(f,R,vals));T=(A,b);assert clocks(r,T)==c and d1(A)==d
 e=discrepancy(f,[a for row in A for a in row],[a for row in A0 for a in row]);print('completed A discrepancy',e,flush=True);assert e<1e-12
 gzwrite('exact-tables.json.gz',{'Baker10-nearby':dict(order=10,family='Baker-Dormand',**store(r,T))})
 dump('reconstruction.json',dict(affineRank=len(R),variables=len(K),backwardRank=len(P),remainingFree=len(F1),maxADiscrepancy=e,maxClockDiscrepancy=discrepancy(f,c,c0),maxWeightDiscrepancy=discrepancy(f,b,b0),chosenExactParameters=[[K[i],list(map(str,v))]for i,v in vals.items()]))
if __name__=='__main__':complete()
