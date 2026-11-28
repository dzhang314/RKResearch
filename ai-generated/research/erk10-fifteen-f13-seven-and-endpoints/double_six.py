"""Exactly two endpoint rows, six distinct nonzero high sites, and all physical scores live."""
from core import *
from scalar import points,gammas
from one_active import defs,model as one,open_states,close_states
from two_active import specs,model as two,states
from three_active import open_abc
from itertools import permutations
from collections import Counter
W=next(points(6));V=[i for i in W if i not in (0,1)];H=[0,*V];G=gammas(H)

def leading(a,b,ell,leak):
 y=[0]+[a]*ell+[b]
 yield y
 if not leak:
  for k in range(1,len(y)):
   yield y[:k]+[0]+y[k:]

def setup(R,y,nn,model,response,L):
 d={z:[]for z in H}
 for z,x in zip(y,R):d[z].append(x)
 rem={z:nn[z]-y.count(z)for z in H}
 assert all(j>=0 for j in rem.values())
 if any(rem[z]==0 and not d[z]for z in rem):raise AssertionError
 for z in rem:
  if rem[z]:continue
  L=L&{u*I(G[z])%p for _,u in pool(W[z],tuple(d[z]))}
  if not L:return None
 cols=[model(z,x)for z,x in zip(y,R)]
 local=[solve(list(zip(*cols[:i])) if i else [[]]*6,response(z,x),i)for i,(z,x) in enumerate(zip(y,R))]
 assert all(s is not None for s in local)
 return list(zip(*cols)), L,d,rem,local

def walk(U,L,d,rem,local,model,sample,C,y,R,cl,filename):
 i=len(y);C[i]+=1
 if i==10:
  if cl is None:return
  return terminal(W,H,G,y,R,local,L,C,filename)
 for z in H:
  if not rem[z]:continue
  for rr,row,c2 in sample(U,i,z,L,cl):
   zz=L
   if rem[z]==1:zz=L&{u*I(G[z])%p for _,u in pool(W[z],tuple(d[z])+(rr,))}
   if not zz:continue
   y.append(z);R.append(rr);local.append(row);d[z].append(rr);rem[z]-=1
   if walk([list(a)+[b]for a,b in zip(U,model(z,rr))],zz,d,rem,local,model,sample,C,y,R,c2,filename):return True
   y.pop();R.pop();local.pop();d[z].pop();rem[z]+=1

def run_one(leak):
 C=Counter();lam=S1 if leak else {0}
 for nn0 in counts(5,3):
  nn={0:2,**dict(zip(V,nn0))}
  for a,b in product(V,repeat=2):
   if nn[a]<2 or nn[b]<2 or (a==b and nn[a]<3):continue
   qa=-a*a*I(2)%p
   for ell in range(1,nn[a]-(a==b)):
    for qb in range(p)if a==b else (0,):
     vb=(-a*I(2)*(b*b*I(2)+qb))%p
     if not vb:continue
     for y in leading(a,b,ell,leak):
      R=[(0,0,0)if not z else (qa,0,0)for z in y];R[-1]=(qb,vb,0)
      rhs=defs(a,b,0,0,0)
      m=lambda z,r:one(z,r[0],r[1])
      st=setup(R,y,nn,m,lambda y,r:rhs(y,*r),lam)
      if st is None:continue
      def sample(U,i,z,L,cl):
       rep=nn[z]>1 and z!=0
       if cl is None:yield from open_states(U,i,z,a,b,rep,leak)
       else:yield from close_states(U,i,z,a,b,rep,leak,cl,L,G[z],W[z],nn[z])
      if walk(*st,m,sample,C,y,R,None,'double-6-one-F13.json'):return True
 print('two endpoints, six labels, one active leak',int(leak),dict(C),flush=True)

def run_two(leak):
 C=Counter();lam=S1 if leak else {0}
 for nn0 in counts(5,3):
  nn={0:2,**dict(zip(V,nn0))}
  for a,b in permutations(V,2):
   if nn[a]<2 or nn[b]<2:continue
   qa=-a*a*I(2)%p
   for ell in range(1,nn[a]):
    for qb in range(1,p):
     for y in leading(a,b,ell,leak):
      R=[(0,0)if not z else (qa,0)for z in y];R[-1]=(qb,0)
      rhs=specs(a,b,qa,qb)
      m=lambda z,r:two(z,r[0])
      st=setup(R,y,nn,m,lambda y,r:rhs(y,r[0],0,0),lam)
      if st is None:continue
      def sample(U,i,z,L,cl):
       ac=z in (a,b)
       pure=z!=0 and nn[z]>=2 and (not ac or nn[z]>=3)
       yield from states(U,i,z,ac,leak or pure,cl,L,G[z],W[z],nn[z],rhs)
      if walk(*st,m,sample,C,y,R,None,'double-6-two-F13.json'):return True
 print('two endpoints, six labels, two active leak',int(leak),dict(C),flush=True)

def run_three():
 C=Counter()
 for a,b,c in permutations(V,3):
  ac={a,b,c};nn={z:1+int(z in ac)for z in V};nn[0]=2
  for qa,qb,qc,rhs in open_abc(a,b,c):
   Q={0:0,a:qa,b:qb,c:qc}
   for y in ([0,a,b,c],[0,0,a,b,c],[0,a,0,b,c],[0,a,b,0,c]):
    R=[(Q[z],z*z*Q[z]%p)for z in y]
    m=lambda z,r:two(z,r[0])
    st=setup(R,y,nn,m,lambda y,r:rhs(y,r[0]),{0})
    if st is None:continue
    def sample(U,i,z,L,cl):
     for v,k in aff_proj(U,rhs(z,0),i,[rhs(z,1)]if z in ac else []):
      q=v[0]if v else 0
      if z in ac and not q:continue
      yield (q,z*z*q%p),k,cl
    if walk(*st,m,sample,C,y,R,True,'double-6-three-F13.json'):return True
 print('two endpoints, six labels, three active',dict(C),flush=True)

if __name__=='__main__':
 if run_one(True):exit()
 if run_two(True):exit()
 if run_three():exit()
 if run_two(False):exit()
 run_one(False)
