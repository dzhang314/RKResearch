"""Two grade-two support labels with exact projected D4 and D5 weights."""
from contact7 import *
from two_active import specs,states,model
from itertools import permutations

def run(mesh,W,V,G,hidden_active,leak):
 C=Counter();Z=[1,*V];Lam=union_start(leak)
 zeros={z for z in V if not W[z]}
 for pat in counts(6,2):
  nn={1:1,**dict(zip(V,pat))}
  if any(nn[z]==1 for z in zeros):continue
  for a,b in permutations(Z,2):
   if (1 in (a,b))!=hidden_active:continue
   if any(nn[t]<2 for t in (a,b)if t!=1):continue
   qa=-a*a*I(2)%p
   M=1 if a==1 else nn[a]-int(bool(W[a])or leak)
   for ell in range(1,M+1):
    for qb in S1:
     rhs=specs(a,b,qa,qb)
     y=[0]+[a]*ell+[b];R=[(0,0)]+[(qa,0)]*ell+[(qb,0)]
     cols=[model(z,q)for z,(q,r) in zip(y,R)]
     loc=[solve(list(zip(*cols[:i]))if i else [[]]*6,rhs(z,q,0,0),i)
          for i,(z,(q,r))in enumerate(zip(y,R))]
     assert all(k is not None for k in loc)
     PP={z:[]for z in Z}
     for i,z in enumerate(y[1:],1):PP[z].append(cert(y[:i],R[:i],loc[i],z,R[i]))
     rem={z:nn[z]-y.count(z)for z in Z}
     LL=Lam
     for z in V:
      if not rem[z]:LL=possible(W,G,z,PP[z],LL)
     if not LL:continue
     def rec(U,idx,cl,XX):
      C[idx]+=1
      if idx==10:
       if cl is not None:return terminal_hidden(W,V,G,y,R,loc,XX,C,'two')
       return
      for z in rem:
       if not rem[z]:continue
       ac=z in (a,b)
       nm= z==1 or leak or (nn[z]>=2 and (not ac or nn[z]>=3))
       count0=2 if z==1 else nn[z]
       for (q,r),row,c2 in states(U,idx,z,ac,nm,cl,XX,G.get(z,0),W[z],count0,rhs):
        if z==1 and ac and not q:continue
        rr=(q,r);cc=cert(y,R,row,z,rr)
        X=XX if z==1 or rem[z]>1 else possible(W,G,z,PP[z]+[cc],XX)
        if not X:continue
        y.append(z);R.append(rr);loc.append(row);PP[z].append(cc);rem[z]-=1
        if rec([list(h)+[v]for h,v in zip(U,model(z,q))],idx+1,c2,X):return True
        y.pop();R.pop();loc.pop();PP[z].pop();rem[z]+=1
     if rec(list(zip(*cols)),len(y),None,LL):
      print('two active live x=0 seed',mesh,hidden_active,leak,a,b,ell,qb,pat,flush=True)
      return True
 print('two active, mesh',mesh,'hidden active',int(hidden_active),'leak',int(leak),dict(C),flush=True)

if __name__=='__main__':
 mode=int(sys.argv[1])if len(sys.argv)>1 else -1
 for e,h in ((1,1),(0,1),(1,0),(0,0))if mode<0 else ((mode//2,mode%2),):
  for row in fixtures():
   if run(*row,bool(h),bool(e)):exit()
