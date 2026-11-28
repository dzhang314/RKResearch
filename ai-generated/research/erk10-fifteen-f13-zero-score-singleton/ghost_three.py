from ghost_core import *
from three_active import open_abc,model
from itertools import permutations

def run(mesh,W,V,g,G):
 C=Counter()
 for a,b,c in permutations(V,3):
  active={a,b,c};mm={y:1+int(y in active)for y in V}
  for qa,qb,qc,rhs in open_abc(a,b,c):
   y=[0,a,b,c];R=[(q,z*z*q%p)for z,q in zip(y,[0,qa,qb,qc])]
   cols=[model(z,q)for z,(q,r)in zip(y,R)]
   loc=[solve(list(zip(*cols[:i]))if i else [[]]*6,rhs(z,q),i)
          for i,(z,(q,r))in enumerate(zip(y,R))]
   assert all(x is not None for x in loc)
   pools={z:[]for z in V}
   for z,r in zip(y[1:],R[1:]):pools[z].append(r)
   rem={z:mm[z]-y.count(z)for z in V}
   def rec(U,idx):
    C[idx]+=1
    if idx==9:
     def reads(r,cl):
      if r is None:return [model(u,q)for u,(q,z)in zip(y,R)]
      assert not r
      return [0]*6
     return terminal(W,V,G,g,y,R,loc,{0},True,reads,C,'three')
    for z in rem:
     if not rem[z]:continue
     for q0,row in aff_proj(U,rhs(z,0),idx,[rhs(z,1)]if z in active else []):
      q=q0[0]if q0 else 0
      if z in active and not q:continue
      r=(q,z*z*q%p)
      if rem[z]==1 and not any(s==0 for _,s in pool(W[z],tuple(pools[z])+(r,))):continue
      y.append(z);R.append(r);loc.append(row);pools[z].append(r);rem[z]-=1
      if rec([list(c)+[v]for c,v in zip(U,model(z,q))],idx+1):return True
      y.pop();R.pop();loc.pop();pools[z].pop();rem[z]+=1
   if rec(list(zip(*cols)),len(y)):return True
 print('three active, true zero singleton, mesh',mesh,'ghost',g,dict(C),flush=True)

if __name__=='__main__':
 for u in fixtures():
  if run(*u):break
