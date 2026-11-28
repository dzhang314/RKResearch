"""Three supported labels, both visible pairs plus the live x=0 singleton."""
from contact7 import *
from three_active import model,open_abc,leading
from itertools import permutations,combinations

def run(mesh,W,V,G):
 C=Counter();Z=[1,*V]
 z0=next((z for z in V if not W[z]),None)
 for AA in combinations(V,2):
  if z0 is not None and z0 not in AA:continue
  active={1,*AA}
  nn={z:1+int(z in AA)for z in Z}
  for a,b,c in permutations(active,3):
   for qa,qb,qc,rhs in open_abc(a,b,c):
    for y in leading(a,b,c,z0):
     QQ={0:0,a:qa,b:qb,c:qc}
     R=[(QQ[z],z*z*QQ[z]%p)for z in y]
     cols=[model(z,q)for z,(q,r) in zip(y,R)]
     loc=[solve(list(zip(*cols[:i]))if i else [[]]*6,rhs(z,q),i)
          for i,(z,(q,r))in enumerate(zip(y,R))]
     assert all(k is not None for k in loc)
     PP={z:[]for z in Z}
     for i,z in enumerate(y[1:],1):PP[z].append(cert(y[:i],R[:i],loc[i],z,R[i]))
     rem={z:nn[z]-y.count(z)for z in Z}
     Lam={0:SCALE}
     for z in V:
      if not rem[z]:Lam=possible(W,G,z,PP[z],Lam)
     if not Lam:continue
     def rec(U,idx,XX):
      C[idx]+=1
      if idx==10:return terminal_hidden(W,V,G,y,R,loc,XX,C,'three')
      for z in rem:
       if not rem[z]:continue
       ac=z in active
       for qs,row in aff_proj(U,rhs(z,0),idx,[rhs(z,1)]if ac else []):
        q=qs[0]if qs else 0
        if ac and not q:continue
        rr=(q,z*z*q%p);cc=cert(y,R,row,z,rr)
        X=XX if z==1 or rem[z]>1 else possible(W,G,z,PP[z]+[cc],XX)
        if not X:continue
        y.append(z);R.append(rr);loc.append(row);PP[z].append(cc);rem[z]-=1
        if rec([list(h)+[v]for h,v in zip(U,model(z,q))],idx+1,X):return True
        y.pop();R.pop();loc.pop();PP[z].pop();rem[z]+=1
     if rec(list(zip(*cols)),len(y),Lam):
      print('three active live x=0 seed',mesh,a,b,c,AA,flush=True)
      return True
 print('three active, mesh',mesh,dict(C),flush=True)

if __name__=='__main__':
 for f in fixtures():
  if run(*f):break
