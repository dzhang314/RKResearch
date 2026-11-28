from ghost_core import *
from two_active import model,specs,states
from itertools import permutations

def run(mesh,W,V,g,G,leak):
 C=Counter();Lam=S1 if leak else {0}
 for cc in counts(5,3):
  mm=dict(zip(V,cc))
  for a,b in permutations(V,2):
   if mm[a]<2 or mm[b]<2:continue
   qa=-a*a*I(2)%p
   for ell in range(1,mm[a]):
    for qb in S1:
     rhs=specs(a,b,qa,qb)
     y=[0]+[a]*ell+[b];R=[(0,0)]+[(qa,0)]*ell+[(qb,0)]
     cols=[model(z,q)for z,(q,r) in zip(y,R)]
     loc=[solve(list(zip(*cols[:i]))if i else [[]]*6,rhs(z,q,0,0),i)
          for i,(z,(q,r))in enumerate(zip(y,R))]
     assert all(x is not None for x in loc)
     pools={z:[]for z in V};pools[a]=R[1:ell+1];pools[b].append(R[-1])
     rem={z:mm[z]-y.count(z)for z in V}
     def rec(U,idx,L,cl):
      C[idx]+=1
      if idx==9:
       if cl is None:return
       def reads(r,cl):
        if r is None:return [model(u,q)for u,(q,z)in zip(y,R)]
        j,n=cl
        return [0,0,0,j*r,0,n*r]
       return terminal(W,V,G,g,y,R,loc,L,cl,reads,C,'two')
      for z in rem:
       if not rem[z]:continue
       ac=z in (a,b)
       live_r=leak or (mm[z]>=2 and (not ac or mm[z]>=3))
       for (q,r),row,cd in states(U,idx,z,ac,live_r,cl,L,G[z],W[z],mm[z],rhs):
        LL=L
        if rem[z]==1:LL=L&{w*I(G[z])%p for _,w in pool(W[z],tuple(pools[z])+((q,r),))}
        if not LL:continue
        y.append(z);R.append((q,r));loc.append(row);pools[z].append((q,r));rem[z]-=1
        if rec([list(c)+[v]for c,v in zip(U,model(z,q))],idx+1,LL,cd):return True
        y.pop();R.pop();loc.pop();pools[z].pop();rem[z]+=1
     if rec(list(zip(*cols)),len(y),Lam,None):return True
 print('two active, true zero singleton, mesh',mesh,'ghost',g,'leak',int(leak),dict(C),flush=True)

if __name__=='__main__':
 for u in fixtures():
  if run(*u,bool(int(sys.argv[1])if len(sys.argv)>1 else 1)):break
