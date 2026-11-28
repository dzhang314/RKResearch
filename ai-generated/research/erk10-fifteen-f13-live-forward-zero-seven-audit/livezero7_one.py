"""One supported grade-two label, visible or genuinely hidden, both D4 lines."""
from contact7 import *
from one_active import defs,model,open_states,close_states

def run(mesh,W,V,G,hidden_active,leak):
 C=Counter();Z=[1,*V];Lam=union_start(leak)
 zeros={z for z in V if not W[z]}
 for pat in counts(6,2):
  nn={1:1,**dict(zip(V,pat))}
  if any(nn[z]==1 for z in zeros):continue
  for a,b in product(Z,repeat=2):
   if (a==1)!=hidden_active:continue
   if (a!=1 and nn[a]<2)or(b!=1 and nn[b]<2)or(a==b and (a==1 or nn[a]<3)):continue
   qa=-a*a*I(2)%p
   n=1 if a==1 else nn[a]-int(bool(W[a])or leak)-int(a==b)
   for ell in range(1,n+1):
    for qb in range(p)if a==b else (0,):
     vb=-a*I(2)*(b*b*I(2)+qb)%p
     if not vb:continue
     y=[0]+[a]*ell+[b];R=[(0,0,0)]+[(qa,0,0)]*ell+[(qb,vb,0)]
     ini=defs(a,b,0,0,0)
     cols=[model(z,q,v)for z,(q,v,r) in zip(y,R)]
     loc=[solve(list(zip(*cols[:i]))if i else [[]]*6,ini(z,q,v,r),i)
          for i,(z,(q,v,r))in enumerate(zip(y,R))]
     assert all(x is not None for x in loc)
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
       if cl is not None:return terminal_hidden(W,V,G,y,R,loc,XX,C,'one')
       return
      for z in rem:
       if not rem[z]:continue
       repeat=z==1 or nn[z]>1
       if cl is None:
        opts=open_states(U,idx,z,a,b,repeat,leak)
       else:
        # The hidden row is never a prescribed output-cofactor singleton.
        count0=2 if z==1 else nn[z]
        opts=close_states(U,idx,z,a,b,repeat,leak,cl,XX,G.get(z,0),W[z],count0)
       for (q,v,r),row,cd in opts:
        rr=(q,v,r);cc=cert(y,R,row,z,rr)
        X=XX if z==1 or rem[z]>1 else possible(W,G,z,PP[z]+[cc],XX)
        if not X:continue
        y.append(z);R.append(rr);loc.append(row);PP[z].append(cc);rem[z]-=1
        if rec([list(c)+[i]for c,i in zip(U,model(z,q,v))],idx+1,cd,X):return True
        y.pop();R.pop();loc.pop();PP[z].pop();rem[z]+=1
     if rec(list(zip(*cols)),len(y),None,LL):
      print('one active live x=0 seed',mesh,hidden_active,leak,a,b,ell,qb,pat,flush=True)
      return True
 print('one active, mesh',mesh,'hidden active',int(hidden_active),'leak',int(leak),dict(C),flush=True)

if __name__=='__main__':
 mode=int(sys.argv[1])if len(sys.argv)>1 else -1
 for e,h in ((1,1),(0,1),(1,0),(0,0))if mode<0 else ((mode//2,mode%2),):
  for row in fixtures():
   if run(*row,bool(h),bool(e)):exit()
