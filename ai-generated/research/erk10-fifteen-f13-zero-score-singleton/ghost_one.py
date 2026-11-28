from ghost_core import *
from one_active import defs,model,open_states,close_states

def run(mesh,W,V,g,G,leak):
 C=Counter();Lam=S1 if leak else {0}
 for cc in counts(5,3):
  mm=dict(zip(V,cc))
  for a,b in product(V,repeat=2):
   if mm[a]<2 or mm[b]<2 or (a==b and mm[a]<3):continue
   qa=-a*a*I(2)%p
   for ell in range(1,mm[a]-int(a==b)):
    for qb in range(13)if a==b else (0,):
     vb=-a*I(2)*(b*b*I(2)+qb)%p
     if not vb:continue
     y=[0]+[a]*ell+[b];R=[(0,0,0)]+[(qa,0,0)]*ell+[(qb,vb,0)]
     ini=defs(a,b,0,0,0)
     cols=[model(z,q,v)for z,(q,v,r) in zip(y,R)]
     loc=[solve(list(zip(*cols[:i]))if i else [[]]*6,ini(z,q,v,r),i)
          for i,(z,(q,v,r))in enumerate(zip(y,R))]
     assert all(x is not None for x in loc)
     pools={z:[]for z in V};pools[a]=R[1:ell+1];pools[b].append(R[-1])
     rem={z:mm[z]-y.count(z)for z in V}
     def rec(U,idx,L,cl):
      C[idx]+=1
      if idx==9:
       if cl is None:return
       def reads(r,cl):
        if r is None:return [model(u,q,v)for u,(q,v,z)in zip(y,R)]
        e,d,j=cl
        return [0,0,0,j*r,0,d*r]
       return terminal(W,V,G,g,y,R,loc,L,cl,reads,C,'one')
      for z in rem:
       if not rem[z]:continue
       if cl is None:opts=open_states(U,idx,z,a,b,mm[z]>1,leak)
       else:opts=close_states(U,idx,z,a,b,mm[z]>1,leak,cl,L,G[z],W[z],mm[z])
       for (q,v,r),row,cd in opts:
        LL=L
        if rem[z]==1:LL=L&{w*I(G[z])%p for _,w in pool(W[z],tuple(pools[z])+((q,v,r),))}
        if not LL:continue
        y.append(z);R.append((q,v,r));loc.append(row);pools[z].append((q,v,r));rem[z]-=1
        if rec([list(c)+[u]for c,u in zip(U,model(z,q,v))],idx+1,LL,cd):return True
        y.pop();R.pop();loc.pop();pools[z].pop();rem[z]+=1
     if rec(list(zip(*cols)),len(y),Lam,None):return True
 print('one active, true zero singleton, mesh',mesh,'ghost',g,'leak',int(leak),dict(C),flush=True)

if __name__=='__main__':
 for u in fixtures():
  if run(*u,bool(int(sys.argv[1])if len(sys.argv)>1 else 1)):break
