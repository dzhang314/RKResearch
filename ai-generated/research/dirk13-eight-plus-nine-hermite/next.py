from branch import *
def res(N):
 U=tr(N,Wp[3]);H=tr(N,G);w4=tr(N,Wp[4]);yg=tr(N,[mul(y,g)for y,g in zip(yv,G)])
 P4=[mul(b,pw(xi,4))for b,xi in zip(B,x)];J=[u-v/4 for u,v in zip(U,Wp[4])];E5=[u-v/5 for u,v in zip(w4,Wp[5])]
 # Context C·G on a primitive also includes a known scalar commutator
 # term in the old decoder transfer: the input primitive q maps to Jq,
 # and G kills x*Jq − an old-copy interpolant (degree ≤7 and adjusted).
 # For yG projected onto Z, the correction contains Jq etc; restricting
 # to F contrasts yields a simple sufficient direct zero read here.
 return [*resp(N),dot(P4,U),dot(P4,H),*(dot(w4,f)for f in T),*(dot(yg,f)for f in T)]
# true E4/E5 and C(G)·N f right sides (constant adjoint contractions).
P4=[mul(b,pw(xi,4))for b,xi in zip(B,x)]
rhs2=[*rhs,dot(Wp[4],P4)/4,Z,*(dot(Wp[5],f)/5 for f in T),Z,Z,Z]
M2=list(map(list,zip(*(res(d)for d in V))));U0=res(N);b2=[b-a for a,b in zip(U0,rhs2)]
par=linear(M2,b2)
print('14 true linear projected reads consistently solved:',par is not None,flush=True)
if par is not None:
 for u,d in zip(par,V):
  for i,row in enumerate(d):N[i]=[v+mul(u,z)for v,z in zip(N[i],row)]
 assert res(N)==rhs2
 chk(N)
else:
 for ns in (2,5,7,8):
  endpoints=list(range(6+ns))
  par=linear([M2[i]for i in endpoints],[b2[i]for i in endpoints]);print(ns,'extra prefix solvable',par is not None,flush=True)
 else:
  testlist=[(6,7,8,9,10),(8,9,10,11,12,13),(6,7,11,12,13)]
  for qs in testlist:
   p=linear([M2[i]for i in [*range(6),*qs]],[b2[i]for i in [*range(6),*qs]]);print(qs,'solvable',p is not None,flush=True)
def rank(M):
 T0=[r[:]for r in M];m=len(M);n=len(T0[0]);i=0
 for j in range(n):
  k=next((k for k in range(i,m)if T0[k][j]),None)
  if k is None:continue
  T0[i],T0[k]=T0[k],T0[i];z=inv(T0[i][j]);T0[i]=[mul(v,z)for v in T0[i]]
  for k in range(i+1,m):
   v=T0[k][j]
   if v:T0[k]=[a-mul(v,b)for a,b in zip(T0[k],T0[i])]
  i+=1
  if i==m:break
 return i
print('true matrix/aug rank',rank(M2),rank([r+[v]for r,v in zip(M2,b2)]),flush=True)
ps=linear(M2[:13],b2[:13]);assert ps is not None
Np=[r[:]for r in N]
for a,dd in zip(ps,V):
 for i,row in enumerate(dd):Np[i]=[q+mul(a,z)for q,z in zip(Np[i],row)]
assert res(Np)[:13]==rhs2[:13] and res(Np)[13]!=rhs2[13];chk(Np)
import branch
branch.N=Np;branch.AA,branch.bb=fold(Np);branch.main('repaired17.json')
