"""Three exactly active interior pairs: actual short-word and local kernels."""
from itertools import permutations
from collections import Counter
from core import *
from scalar import points,gammas
def model(y,q):return [1,y,y*y%p,y**3%p,q,y*q%p]
def qpol(V,vals):
 zs=mv.solveUni([[1,y,y*y]for y in V],vals)
 return lambda y:dot(zs,[1,y,y*y])
def open_abc(a,b,c):
 qa=-a*a*I(2)%p
 for qb in range(1,p):
  v=(b*b*I(2)+qb)%p
  g0=2*a*I(3)%p
  g1=(a*v-b**3*I(3))*I(qb)%p
  h1=-a*v*I(2)*I(qb)%p
  def G(y):return (g0+(g1-g0)*(y-a)*I(b-a))%p
  def H(y):return h1*(y-a)*I(b-a)%p
  j0=a*a*I(2)%p
  j1=(a*a*v-b**4*I(4))*I(qb)%p
  n0=0;n1=a*H(b)%p
  A=[[a,b],[a*a,b*b],[qa,qb]]
  X=[c*c*I(2)%p,c**3*I(3)%p,0]
  for (qc,),r in aff_proj(A,X,2,[[X[0]+1,X[1]+G(c),H(c)]]):
   if not qc:continue
   pc=r[0]
   assert not r[1],r
   nc=dot(pc,[a*qa,b*qb])*I(qc)%p
   jc=(dot(pc,[a**3,b**3])-c**4*I(4))*I(qc)%p
   J=qpol([a,b,c],[j0,j1,jc]);N=qpol([a,b,c],[n0,n1,nc])
   def rhs(y,q):
    return [y,(y*y*I(2)+q)%p,(y**3*I(3)+G(y)*q)%p,
      (y**4*I(4)+J(y)*q)%p,H(y)*q%p,N(y)*q%p]
   yield qa,qb,qc,rhs

def leading(a,b,c,z):
 yield [0,a,b,c]
 if z==a:
  yield [0,a,a,b,c]
  yield [0,a,b,a,c]
 if z==b:yield [0,a,b,b,c]

def run(mesh):
 W=list(points())[mesh];V=[y for y in W if y not in (0,1)];G=gammas(V)
 C=Counter()
 z=next((y for y in V if not W[y]),None)
 for a,b,c in permutations(V,3):
  ac={a,b,c};nn={y:1+int(y in ac)for y in V}
  if z is not None and z not in ac:continue
  for qa,qb,qc,rhs in open_abc(a,b,c):
   QQ={a:qa,b:qb,c:qc,0:0}
   for y in leading(a,b,c,z):
    q=[QQ[t]for t in y]
    R=[(v,t*t*v%p)for t,v in zip(y,q)]
    cols=[model(t,v)for t,v in zip(y,q)]
    old=[solve(list(zip(*cols[:i]))if i else [[]]*6,rhs(t,v),i)for i,(t,v)in enumerate(zip(y,q))]
    assert all(x is not None for x in old)
    rem={t:nn[t]-y.count(t)for t in V}
    d={t:[]for t in V}
    for t,r in zip(y[1:],R[1:]):d[t].append(r)
    C['forced head options']+=1
    def rec(U,idx):
     C[idx]+=1
     if idx==10:return terminal(W,V,G,y,R,old,{0},C,'three-active-F13.json')
     for t in rem:
      if not rem[t]:continue
      fixed=rhs(t,0)
      for v,row in aff_proj(U,fixed,idx,[rhs(t,1)]if t in ac else []):
       q0=v[0]if v else 0
       if t in ac and not q0:continue
       r=(q0,t*t*q0%p)
       if rem[t]==1 and not any(u==0 for w,u in pool(W[t],tuple(d[t])+(r,))):continue
       y.append(t);R.append(r);old.append(row);d[t].append(r);rem[t]-=1
       if rec([list(c)+[w]for c,w in zip(U,model(t,q0))],idx+1):return True
       y.pop();R.pop();old.pop();d[t].pop();rem[t]+=1
    if rec(list(zip(*cols)),len(y)):
     print('Winner mesh',mesh,'three active',a,b,c,flush=True);return True
 print('three active, mesh',mesh,dict(C),flush=True)
if __name__=='__main__':
 for j in list(map(int,sys.argv[1:]))or list(range(9)):
  if run(j):break
