"""One supported u label: genuinely constructive short-word decoder at seven sites."""
from collections import Counter
from itertools import product
import sys
from core import *
from scalar import points,gammas

def defs(a,b,e,d,j):
 beta=(-2+4*b*I(3*a))%p
 zeta=(b*b*I(a)-2*a)%p
 def rhs(y,q,v,r):
  return [y,(y*y*I(2)+q)%p,(y**3*I(3)+2*a*I(3)*q+beta*v)%p,
    (y**4*I(4)+a*a*I(2)*q+zeta*v+j*r)%p,v,d*r%p]
 return rhs

def model(z,q,v):
 return [1,z,z*z%p,z**3%p,q,v]

def open_states(A,idx,y,a,b,repeat,leak):
 # Solve physically and obtain the direction at the first nonzero residual.
 beta=(-2+4*b*I(3*a))%p
 zeta=(b*b*I(a)-2*a)%p
 def rhs(q,v,j,d):
  return [y,(y*y*I(2)+q)%p,(y**3*I(3)+2*a*I(3)*q+beta*v)%p,
    (y**4*I(4)+a*a*I(2)*q+zeta*v+j)%p,v,d]
 slots=([0]if y==a else [])+([1]if repeat and (not leak or y==b)else [])+([2,3]if (leak or repeat) else [])
 cols=[rhs(*(int(i==j)for i in range(4)))for j in slots]
 for z,rr in aff_proj(A,rhs(0,0,0,0),idx,cols):
  q,v,j,d=[dict(zip(slots,z)).get(k,0)for k in range(4)]
  vec=((y-b)*v%p,d,j);r=next((x for x in vec if x),0)
  cl=tuple(x*I(r)%p for x in vec)if r else None
  yield (q,v,r),rr,cl

def close_states(A,idx,y,a,b,repeat,leak,cl,lambda_options,gw,W,count):
 e,d,j=cl
 rhs=defs(a,b,e,d,j)
 # If the pure chart must be silent, lone ordinary labels have r=0;
 # if leaked, their physical r is imposed by the nonzero pooled cofactor.
 if leak and count==1:
  for L in lambda_options:
   r=L*gw*I(W)%p
   rr=solve(A,rhs(y,0,0,r),idx)
   if rr is not None:yield (0,0,r),rr,cl
  return
 slots=[(1,0,0)] if y==a else []
 if repeat or leak:
  if e:
   if repeat:slots.append((0,1,(y-b)%p))
  else:
   if y==b and repeat:slots.append((0,1,0))
   slots.append((0,0,1))
 cols=[rhs(y,*x)for x in slots]
 for vals,rr in aff_proj(A,rhs(y,0,0,0),idx,cols):
  z=tuple(sum(a*b for a,b in zip(vals,c))%p for c in zip(*slots))if slots else (0,0,0)
  yield z,rr,cl

def run(num,leak,like=None):
 W=list(points())[num];V=[y for y in W if y not in (0,1)];G=gammas(V)
 C=Counter()
 zeros={y for y in V if not W[y]}
 all_lam=S1 if leak else {0}
 for cc in counts():
  mm=dict(zip(V,cc))
  if any(mm[y]<2 for y in zeros):continue
  for a,b in product(V,repeat=2):
   if mm[a]<2 or mm[b]<2 or (a==b and mm[a]<3):continue
   if like=='equal' and a!=b:continue
   if like=='distinct' and a==b:continue
   qa=-a*a*I(2)%p
   total=mm[a]-(2 if a==b else int(bool(W[a]) or leak))
   for ell in range(1,total+1):
    for qb in range(p) if a==b else (0,):
     vb=(-a*I(2)*(b*b*I(2)+qb))%p
     if not vb:continue
     y=[0]+[a]*ell+[b]
     R=[(0,0,0)]+[(qa,0,0)]*ell+[(qb,vb,0)]
     init=defs(a,b,0,0,0)
     cols=[model(z,q,v)for z,(q,v,r) in zip(y,R)]
     local=[solve(list(zip(*cols[:i]))if i else [[]]*6,init(z,q,v,r),i)
            for i,(z,(q,v,r))in enumerate(zip(y,R))]
     assert all(x is not None for x in local)
     dct={z:[]for z in V}
     dct[a]=R[1:ell+1]
     dct[b].append(R[-1])
     rem={z:mm[z]-y.count(z)for z in V}
     assert rem[b]
     L=all_lam.copy()
     if not rem[a]:
      L&={h*I(G[a])%p for w,h in pool(W[a],tuple(dct[a]))}
     if not L:continue
     def rec(U,idx,L,cl):
      C[idx]+=1
      if idx==10:
       if cl is None:return
       return terminal(W,V,G,y,R,local,L,C,'one-active-F13.json')
      for z in rem:
       if not rem[z]:continue
       if cl is None:
        opts=open_states(U,idx,z,a,b,mm[z]>1,leak)
       else:
        opts=close_states(U,idx,z,a,b,mm[z]>1,leak,cl,L,G[z],W[z],mm[z])
       for (q,v,r),row,cd in opts:
        ll=L
        if rem[z]==1:
         X={u*I(G[z])%p for w,u in pool(W[z],tuple(dct[z])+((q,v,r),))}
         ll=L&X
        if not ll:continue
        y.append(z);R.append((q,v,r));local.append(row);dct[z].append((q,v,r));rem[z]-=1
        if rec([list(c)+[x]for c,x in zip(U,model(z,q,v))],idx+1,ll,cd):return True
        y.pop();R.pop();local.pop();dct[z].pop();rem[z]+=1
     if rec(list(zip(*cols)),len(y),L,None):
      print('Winner mesh',num,'leak',leak,'initial',a,b,ell,qb,'multiplicities',cc,flush=True)
      return True
 print('one active, mesh',num,'leak',int(leak),'early-contact',like,dict(C),flush=True)
if __name__=='__main__':
 mode=int(sys.argv[1])if len(sys.argv)>1 else 1
 names=list(map(int,sys.argv[2:]))or list(range(9))
 for j in names:
  if run(j,bool(mode)):break
