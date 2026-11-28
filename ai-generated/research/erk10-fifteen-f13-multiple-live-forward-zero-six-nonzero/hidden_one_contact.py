from hidden_core import *
Nhidden=int(sys.argv[1]) if len(sys.argv)>1 else 2
assert Nhidden in (2,3)
from hidden_contact import *
from one_active import defs,model,open_states,close_states

def run(a_only=None):
 C=Counter()
 for put in counts(5,4-Nhidden):
  nn={1:Nhidden,**dict(zip(V,put))}
  for a,b in product(Z,repeat=2):
   if a_only is not None and (a==1)!=a_only:continue
   if (a!=1 and nn[a]<2)or (b!=1 and nn[b]<2)or (a==b and a!=1 and nn[a]<3):continue
   qa=-a*a*I(2)%p
   N=nn[a]-int(a==b)-int(a!=1)
   for ell in range(1,N+1):
    for qb in range(p)if a==b else (0,):
     vb=-a*I(2)*(b*b*I(2)+qb)%p
     if not vb:continue
     y=[0]+[a]*ell+[b];R=[(0,0,0)]+[(qa,0,0)]*ell+[(qb,vb,0)]
     ini=defs(a,b,0,0,0)
     cols=[model(z,q,v)for z,(q,v,r) in zip(y,R)]
     loc=[solve(list(zip(*cols[:i]))if i else [[]]*6,ini(z,q,v,r),i)
          for i,(z,(q,v,r))in enumerate(zip(y,R))]
     assert all(x is not None for x in loc)
     ppm={z:[]for z in Z}
     for i,z in enumerate(y[1:],1):ppm[z].append(data(y[:i],R[:i],loc[i],z,R[i]))
     rem={z:nn[z]-y.count(z)for z in Z}
     def rec(U,idx,cl,mask):
      C[idx]+=1
      if idx==10:
       if cl is not None:return terminal_hidden(y,R,loc,C,'one')
       return
      for z in rem:
       if not rem[z]:continue
       rep=z==1 or nn[z]>1
       if cl is None:
        opts=open_states(U,idx,z,a,b,rep,False)
       else:
        opts=close_states(U,idx,z,a,b,rep,False,cl,{0},0,W[z],nn[z])
       for (q,v,r),row,cd in opts:
        pp=data(y,R,row,z,(q,v,r))
        ms=mask if z==1 or rem[z]>1 else cut(mask,z,ppm[z]+[pp])
        if not ms:continue
        y.append(z);R.append((q,v,r));loc.append(row);ppm[z].append(pp);rem[z]-=1
        if rec([list(c)+[i]for c,i in zip(U,model(z,q,v))],idx+1,cd,ms):return True
        y.pop();R.pop();loc.pop();ppm[z].pop();rem[z]+=1
     if rec(list(zip(*cols)),len(y),None,ALL):
      print('one active hidden',a_only,'at',a,b,ell,qb,put,flush=True)
      return True
 print('one active, live high x=0 count',Nhidden,'only active hidden',a_only,dict(C),flush=True)

if __name__=='__main__':
 if not run(True):run(False)
