from hidden_core import *
Nhidden=int(sys.argv[1]) if len(sys.argv)>1 else 2
assert Nhidden in (2,3)
from two_active import specs,states,model
from itertools import permutations

def run(hidden_supported=None):
 C=Counter()
 for put in counts(5,4-Nhidden):
  nn={1:Nhidden,**dict(zip(V,put))}
  for a,b in permutations(Z,2):
   if hidden_supported is not None and (1 in (a,b))!=hidden_supported:continue
   if any(nn[t]<2 for t in (a,b)if t!=1):continue
   qa=-a*a*I(2)%p
   M=nn[a]-int(a!=1)
   for ell in range(1,M+1):
    for qb in S1:
     rhs=specs(a,b,qa,qb)
     y=[0]+[a]*ell+[b];R=[(0,0)]+[(qa,0)]*ell+[(qb,0)]
     cols=[model(z,q)for z,(q,r) in zip(y,R)]
     loc=[solve(list(zip(*cols[:i]))if i else [[]]*6,rhs(z,q,0,0),i)
          for i,(z,(q,r))in enumerate(zip(y,R))]
     assert all(s is not None for s in loc)
     pool0={z:[]for z in Z};pool0[a]=R[1:ell+1];pool0[b].append(R[-1])
     rem={z:nn[z]-y.count(z)for z in Z}
     def rec(U,idx,cl):
      C[idx]+=1
      if idx==10:
       if cl is not None:return terminal_hidden(y,R,loc,C,'two')
       return
      for z in rem:
       if not rem[z]:continue
       ac=z in (a,b)
       newmode=z==1 or (nn[z]>=2 and (not ac or nn[z]>=3))
       # Its W argument is used only for a discharged weighted singleton
       # and is not used on the hidden row, which is deliberately free.
       count0=2 if z==1 else nn[z]
       for (q,r),row,c2 in states(U,idx,z,ac,newmode,cl,{0},0,W[z],count0,rhs):
        if z!=1 and rem[z]==1 and not any(not u for _,u in pool(W[z],tuple(pool0[z])+((q,r),))):continue
        y.append(z);R.append((q,r));loc.append(row);pool0[z].append((q,r));rem[z]-=1
        if rec([list(h)+[v]for h,v in zip(U,model(z,q))],idx+1,c2):return True
        y.pop();R.pop();loc.pop();pool0[z].pop();rem[z]+=1
     if rec(list(zip(*cols)),len(y),None):
      print('two active hidden',hidden_supported,'at',a,b,ell,qb,put,flush=True)
      return True
 print('two active, live high x=0 count',Nhidden,'hidden active',hidden_supported,dict(C),flush=True)

if __name__=='__main__':
 if not run(True):run(False)
