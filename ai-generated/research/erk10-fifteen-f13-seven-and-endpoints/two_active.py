"""Two distinct supported grade-two labels, both silent and leaking grade-four line."""
from core import *
from scalar import points,gammas
from collections import Counter
from itertools import permutations,product
def model(y,q):
 return [1,y,y*y%p,y**3%p,q,y*q%p]
def specs(a,b,qa,qb):
 x=(b*b*I(2)+qb)%p
 G={a:2*a*I(3)%p,b:(a*x-b**3*I(3))*I(qb)%p}
 H={a:0,b:-a*x*I(2)*I(qb)%p}
 J={a:a*a*I(2)%p,b:(a*a*x-b**4*I(4))*I(qb)%p}
 N={a:0,b:a*H[b]%p}
 def rhs(y,q,j,n):
  return [y,(y*y*I(2)+q)%p,(y**3*I(3)+G.get(y,0)*q)%p,
          (y**4*I(4)+J.get(y,0)*q+j)%p,H.get(y,0)*q%p,(N.get(y,0)*q+n)%p]
 return rhs

def states(U,idx,y,active,newmode,cl,L,G,W,nn,rhs):
 Z=rhs(y,0,0,0)
 v0=rhs(y,1,0,0)
 if cl is None:
  slots=([0]if active else [])+([1,2]if newmode else [])
  V=[v0 if t==0 else rhs(y,0,int(t==1),int(t==2)) for t in slots]
  for z,row in aff_proj(U,Z,idx,V):
   q,j,n=[dict(zip(slots,z)).get(t,0)for t in range(3)]
   r=j or n
   cd=(j*I(r)%p,n*I(r)%p) if r else None
   yield (q,r),row,cd
 elif nn==1 and newmode:
  j,n=cl
  for l in L:
   r=l*G*I(W)%p
   row=solve(U,rhs(y,0,j*r,n*r),idx)
   if row is not None:yield (0,r),row,cl
 else:
  slots=([0]if active else [])+([1]if newmode else [])
  j,n=cl
  V=[v0 if t==0 else rhs(y,0,j,n)for t in slots]
  for z,row in aff_proj(U,Z,idx,V):
   q,r=[dict(zip(slots,z)).get(t,0)for t in range(2)]
   yield (q,r),row,cl

def run(mesh,leak):
 W=list(points())[mesh];V=[z for z in W if z not in (0,1)];G=gammas(V)
 C=Counter();zeros={z for z in V if not W[z]}
 modes=S1 if leak else {0}
 for comp in counts():
  nn=dict(zip(V,comp))
  if any(nn[z]==1 for z in zeros):continue
  for a,b in permutations(V,2):
   if nn[a]<2 or nn[b]<2:continue
   qa=-a*a*I(2)%p
   if nn[a]+nn[b]==5 and any(nn[z]>1 for z in V if z not in (a,b)):raise AssertionError
   mxa=nn[a]-int(bool(W[a]) or leak)
   for ell in range(1,mxa+1):
    for qb in range(1,p):
     rr=specs(a,b,qa,qb)
     y=[0]+[a]*ell+[b];R=[(0,0)]+[(qa,0)]*ell+[(qb,0)]
     cols=[model(z,q)for z,(q,r) in zip(y,R)]
     local=[solve(list(zip(*cols[:i]))if i else [[]]*6,rr(z,q,0,0),i)
           for i,(z,(q,r))in enumerate(zip(y,R))]
     assert all(s is not None for s in local)
     rem={z:nn[z]-y.count(z)for z in V}
     s={z:[]for z in V};s[a]=R[1:ell+1];s[b].append(R[-1])
     L=modes.copy()
     if not rem[a]:
      L&={u*I(G[a])%p for w,u in pool(W[a],tuple(s[a]))}
     if not L:continue
     def rec(U,idx,L,cl):
      C[idx]+=1
      if idx==10:
       if cl is None:return
       return terminal(W,V,G,y,R,local,L,C,'two-active-F13.json')
      for z in rem:
       if not rem[z]:continue
       act=z in (a,b)
       newmode=leak or (nn[z]>=2 and (not act or nn[z]>=3))
       for (q,r),row,c1 in states(U,idx,z,act,newmode,cl,L,G[z],W[z],nn[z],rr):
        ll=L
        if rem[z]==1:
         ll=L&{u*I(G[z])%p for w,u in pool(W[z],tuple(s[z])+((q,r),))}
        if not ll:continue
        y.append(z);R.append((q,r));local.append(row);s[z].append((q,r));rem[z]-=1
        if rec([list(c)+[v]for c,v in zip(U,model(z,q))],idx+1,ll,c1):return True
        y.pop();R.pop();local.pop();s[z].pop();rem[z]+=1
     if rec(list(zip(*cols)),len(y),L,None):
      print('Winner mesh',mesh,'leak',leak,'initial',a,b,ell,qb,'multiplicities',comp,flush=True)
      return True
 print('two active, mesh',mesh,'leak',int(leak),dict(C),flush=True)
if __name__=='__main__':
 mode=int(sys.argv[1])if len(sys.argv)>1 else 1
 meshes=list(map(int,sys.argv[2:]))or list(range(9))
 for j in meshes:
  if run(j,bool(mode)):break
