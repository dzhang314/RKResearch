from hidden_core import *
from hidden_contact import *
from three_active import model,open_abc
from itertools import combinations,permutations

def leading(a,b,c,nn,A):
 yield [0,a,b,c]
 # If a pure visible pair would repeat here it would be fully closed at its
 # same nonzero q and nonzero W. Only a triple can repeat its first q.
 if a!=1 and nn[a]>=3:
  yield [0,a,a,b,c]
  yield [0,a,b,a,c]
 if b!=1 and nn[b]>=3:
  yield [0,a,b,b,c]

def run(na,ha):
 C=Counter()
 for co in counts(5,3):
  nn={1:1,**dict(zip(V,co))}
  U0=[z for z in Z if z==1 or nn[z]>1]
  for active in combinations(U0,na):
   if (1 in active)!=ha:continue
   for a,b,c in permutations(active,3):
    for qa,qb,qc,rhs in open_abc(a,b,c):
     for y in leading(a,b,c,nn,active):
      QQ={0:0,a:qa,b:qb,c:qc}
      R=[(QQ[z],z*z*QQ[z]%p)for z in y]
      cols=[model(z,q)for z,(q,r) in zip(y,R)]
      loc=[solve(list(zip(*cols[:i]))if i else [[]]*6,rhs(z,q),i)
           for i,(z,(q,r))in enumerate(zip(y,R))]
      assert all(s is not None for s in loc)
      pool0={z:[]for z in Z}
      for i,z in enumerate(y[1:],1):pool0[z].append(data(y[:i],R[:i],loc[i],z,R[i]))
      rem={z:nn[z]-y.count(z)for z in Z}
      def rec(U,idx,mask):
       C[idx]+=1
       if idx==10:return terminal_hidden(y,R,loc,C,'three-or-four')
       for z in rem:
        if not rem[z]:continue
        isA=z in active
        for qs,row in aff_proj(U,rhs(z,0),idx,[rhs(z,1)]if isA else []):
         q=qs[0]if qs else 0
         if isA and nn[z]<=2 and not q:continue
         r=(q,z*z*q%p)
         pp=data(y,R,row,z,r)
         ms=mask if z==1 or rem[z]>1 else cut(mask,z,pool0[z]+[pp])
         if not ms:continue
         y.append(z);R.append(r);loc.append(row);pool0[z].append(pp);rem[z]-=1
         if rec([list(k)+[d]for k,d in zip(U,model(z,q))],idx+1,ms):return True
         y.pop();R.pop();loc.pop();pool0[z].pop();rem[z]+=1
      if rec(list(zip(*cols)),len(y),ALL):
       print('multi active hidden',na,ha,'at',a,b,c,co,flush=True)
       return True
 print('live high x=0, active labels',na,'hidden active',ha,dict(C),flush=True)

if __name__=='__main__':
 for n,ha in ((3,True),(3,False),(4,True)):
  if run(n,ha):break
