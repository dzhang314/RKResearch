"""Solve remaining Curtis backward contractions before exact certification."""
from reconstruct import *
from importlib import util
s=util.spec_from_file_location('cur',Path(__file__).resolve().parent/'reconstruct-curtis.py');cur=util.module_from_spec(s);s.loader.exec_module(cur)
def setup():
 z=json.load(open('source-decimals-curtis.json'));f,c,b=cur.clock_cur(z);r=f.r;n=len(c)
 c0,b0,A0=tuple(map(Q,z['c'])),tuple(map(Q,z['b'])),tuple(tuple(map(Q,a))for a in z['A'])
 keys,E,meta=identify(f,c,b,A0,c0,b0,pairs=[(11,15),(13,16)],p=10);rows,free=eliminate(f,E,len(keys),False)
 assert [keys[k]for k in free]==[(16,8),(16,12),(16,15)]
 def arr(V):
  A=[[f.zero]*i for i in range(n)]
  for k,(i,j)in enumerate(keys):A[i][j]=V[k]
  return tuple(map(tuple,A))
 V0=solve(f,rows,{j:f.zero for j in free});A=arr(V0);M=[]
 for k in free:
  V=solve(f,rows,{j:f.c(j==k)for j in free});M.append(arr({j:f.sub(v,V0[j])for j,v in V.items()}))
 def d1(A,sub=True):
  F=tuple(row+(f.zero,)*(n-i)for i,row in enumerate(A));bc=[f.mul(v,x)for v,x in zip(b,c)]
  return tuple(f.sub(f.dot(bc,col),f.scale(f.mul(b[j],f.sub(f.one,f.power(c[j],2))),Q(1,2))if sub else f.zero)for j,col in enumerate(zip(*F)))
 d0=d1(A);d=d1(M[-1],False);assert all(all(not any(x)for x in d1(U,False))for U in M[:2])
 def dA(d,A):
  F=tuple(row+(f.zero,)*(n-i)for i,row in enumerate(A))
  return tuple(f.dot(d,col)for col in zip(*F))
 def add(a,b):return tuple(f.add(x,y)for x,y in zip(a,b))
 W=[dA(d0,A),dA(d0,M[0]),dA(d0,M[1]),add(dA(d0,M[2]),dA(d,A)),*(dA(d,U)for U in M)]
 T=(A,b);D=G.lcm(*(Q(x).denominator for row in A+(b,)for a in row for x in a))
 def cv(a):return tuple(G.mpz(x*D)for x in a)
 R=[[(j,cv(a))for j,a in enumerate(row)if any(a)]for row in A];one=(r.one,)*n
 @cache
 def av(t):return tuple(r.sum(r.mul(a,v[j])for j,a in row if any(v[j]))for row in R for v in [phi(t)])
 def phi(t):return one if not t else tuple(r.prod(a)for a in zip(*(av(u)for u in t)))
 Eq=[]
 for t in trees(7):
  v=phi(t);zz=[f.scale(f.dot(a,v),Q(1,D**6))for a in W]
  coeff={j:x for j,x in enumerate(zz[1:])if any(x)}
  if not coeff:assert not any(zz[0]);continue
  Eq.append((('d1A',str(t)),coeff,f.neg(zz[0])))
 print('nonzero polynomial contractions',len(Eq),flush=True)
 P,F0=eliminate(f,Eq,6,False);print('linearized rank',len(P),'free monomials',F0,flush=True)
 return f,c,b,keys,rows,free,arr,z,A0,P,F0
def complete():
 f,c,b,keys,rows,free,arr,z,A0,P,F0=setup()
 assert len(P)==3 and F0==[1,3,5]
 # Exact linearization variables: (x,y,z,x*z,y*z,z*z).
 # The equations make x affine in x*z and z constant; the latter
 # identity is checked in the coefficient algebra, not from close decimals.
 zero=f.zero;one=f.one
 def lin(y,q,zz):return solve(f,P,{1:y,3:q,5:zz})
 V=lin(zero,zero,zero);Q1=lin(zero,one,zero);Y1=lin(one,zero,zero);Z1=lin(zero,zero,one)
 assert V[2]==Q1[2]==Y1[2]==Z1[2] and V[0]==Y1[0]==Z1[0]
 z0=V[2];slope=f.sub(Q1[0],V[0])
 q=f.div(f.mul(z0,V[0]),f.sub(one,f.mul(z0,slope)))
 H=lin(zero,q,f.power(z0,2));x=H[0];assert H[2]==z0 and f.mul(x,z0)==q
 Y=lin(one,q,f.power(z0,2));delta=f.sub(Y[4],H[4]);y=f.div(H[4],f.sub(z0,delta))
 M=lin(y,q,f.power(z0,2));assert M[4]==f.mul(y,z0)
 vals={free[0]:x,free[1]:y,free[2]:z0}
 A=arr(solve(f,rows,vals));T=(A,b);assert clocks(f.r,T)==c
 e=discrepancy(f,[v for row in A for v in row],[v for row in A0 for v in row]);print('completed exact Curtis discrepancy',e,flush=True)
 assert e<1e-75
 data=dict(order=10,family='Curtis',**store(f.r,T))
 rep=dict(affineRank=len(rows),variables=len(keys),backwardLinearizedRank=len(P),remainingFreeParameters=0,
  maxClockDiscrepancy=discrepancy(f,c,list(map(Q,z['c']))),maxWeightDiscrepancy=discrepancy(f,b,list(map(Q,z['b']))),maxADiscrepancy=e,
  exactParameters=[[list(keys[k]),list(map(str,v))]for k,v in vals.items()])
 dump('exact-tables-curtis.json',{'Curtis10':data});dump('reconstruction-curtis-completed.json',rep)
if __name__=='__main__':complete()
