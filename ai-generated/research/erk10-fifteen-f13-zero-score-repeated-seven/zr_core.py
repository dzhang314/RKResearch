"""One structurally unscored physical ordinary copy: actual Int-mod13 row actions."""
from ghost_core import *
from collections import Counter
from os import environ
MESH=int(environ.get("RK_MESH",0))
LEAK=bool(int(environ.get("RK_LEAK",0)))
W=list(points(7))[MESH];V=[y for y in W if y not in (0,1)];G=gammas(V)
ALL=(1<<(p**4))-1
def model(y,o,q,v):
 return [o,o*y,o*y*y%p,o*y**3%p,q,v]
def model2(y,o,q):
 return model(y,o,q,y*q%p)

def at_pool(y,coords):
 # Each coordinate is (omega, q[,v],r). The one unscored stage has s_i=1.
 w=[t[0]for t in coords];v=list(zip(*[t[1:]for t in coords]))
 idx=[j for j,s in enumerate(w)if s]
 other=[j for j,s in enumerate(w)if not s]
 if not idx:return ()
 # Only physical live scores are variable; the unscored row contributes its own raw defect.
 A=[[1]*len(idx),*[[t[i]for i in idx]for t in v[:-1]]]
 B=[W[y],*[-sum(a[i]for i in other)%p for a in v[:-1]]]
 sol=solve(A,B,len(idx))
 if sol is None:return ()
 out=[]
 for s in all_affine(*sol):
  if all(s):
   rr=[1]*len(w)
   for j,a in zip(idx,s):rr[j]=a
   out.append((tuple(rr),dot(rr,v[-1])))
 return tuple(out)
from functools import lru_cache
at_pool=lru_cache(16384)(at_pool)

def columns(y,R):
 return [a[0]*z**4%p for z,a in zip(y,R)],[a[-1]for a in R]

def receipt(y,R,row,z,rr):
 Y4,RR=columns(y,R)
 b,K=row
 return rr,((dot(b,Y4)-rr[0]*z**5*I(5))%p,dot(b,RR)),[(dot(a,Y4),dot(a,RR))for a in K]

@lru_cache(11)
def evalmask(y):
 P=[]
 for a,b in product(range(p),repeat=2):
  out=0
  for c,d in product(range(p),repeat=2):
   code=(a-y*c)%p+p*c+p*p*((b-y*d)%p+p*d)
   out|=1<<code
  P.append(out)
 return P

def cut(mask,y,data):
 w=at_pool(y,tuple(v[0]for v in data))
 if not w:return {}
 K=independent((z for _,_,ss in data for z in ss),2)
 M=evalmask(y)
 out={};g=I(G[y])
 for s,rr in w:
  lam=rr*g%p
  if lam not in mask:continue
  if len(K)==2:
   out[lam]=mask[lam];continue
  aa,bb=(g*sum(wi*v[1][j]for wi,v in zip(s,data))%p for j in (0,1))
  if K:
   u,v=K[0];st=0
   for t in range(p):st|=M[((aa+t*u)%p)*p+(bb+t*v)%p]
  else:st=M[aa*p+bb]
  r=(out.get(lam,0)|st)&mask[lam]
  if r:out[lam]=r
 return out

def variant(nn,rem,flags,g,used):
 for z in V:
  if not rem[z]:continue
  if z!=g:
   yield z,1
  else:
   if used or rem[z]>=2:yield z,1
   if not used:yield z,0

def leading(a,b,ell,g,om):
 # The optional unscored row is blind before the second anchor, unless
 # it is itself the second anchor (marked separately with omega=0).
 yy=[0]+[a]*ell+[b]
 OO=[1]*len(yy);OO[-1]=om
 yield yy,OO
 if om:
  for i in range(1,len(yy)):
   yield insert(yy,i,g),insert(OO,i,0)

def prep(nn,y,R,MODEL,initial,g):
 gindices=[i for i,v in enumerate(R)if not v[0]]
 assert not gindices or (len(gindices)==1 and y[gindices[0]]==g)
 used=bool(gindices)
 rem={z:nn[z]-y.count(z)for z in V}
 if any(x<0 for x in rem.values())or (not used and not rem[g]):return
 # A completely blind unscored coordinate cannot precede two
 # still-earlier distinct forward clocks: the two forward
 # residuals are then independent after deleting that coordinate.
 if gindices:
  gg=gindices[0]
  if not any(R[gg][1:]) and len(set(y[gg+1:])|{z for z in V if rem[z]})>=2:return
 M=[MODEL(z,rr)for z,rr in zip(y,R)]
 sols=[solve(list(zip(*M[:i]))if i else [[]]*6,initial(z,rr),i)
       for i,(z,rr) in enumerate(zip(y,R))]
 assert all(s is not None for s in sols)
 data={z:[]for z in V};mask={i:ALL for i in (S1 if LEAK else {0})}
 for i,z in enumerate(y[1:],1):data[z].append(receipt(y[:i],R[:i],sols[i],z,R[i]))
 for z in V:
  if not rem[z]:mask=cut(mask,z,data[z])
 if not mask:return
 return list(zip(*M)),rem,sols,data,mask,used

def terminal(y,R,loc,C,kind,LAM):
 C['complete physical flags']+=1
 n=len(y);assert n==10
 order0=[j for j,r in enumerate(R)if not r[0]]
 assert len(order0)==1
 ghost=order0[0]
 x=[(1-z)%p for z in y]
 idx=[[i for i,z in enumerate(y)if z==u]for u in V]
 pools=[at_pool(u,tuple(R[i]for i in v))for u,v in zip(V,idx)]
 base=[r[0]for r in loc]
 ker=[(i,u)for i,r in enumerate(loc)for u in r[1]]
 Y4,RR=columns(y,R)
 D=[((dot(r,Y4)-R[i][0]*y[i]**5*I(5))%p,dot(r,RR))for i,r in enumerate(base)]
 Z=[(dot(r,Y4),dot(r,RR))for i,r in ker]
 for lam in LAM:
  poss=[[w for w,t in r if t==lam*G[z]%p]for z,r in zip(V,pools)]
  assert all(poss)
  for w0 in product(*poss):
   s=[W[0]]+[0]*9
   for idxs,w in zip(idx,w0):
    for i,k in zip(idxs,w):s[i]=k
   w=[r[0]*z%p for r,z in zip(R,s)]
   assert all(s) and w.count(0)==1
   A,B=[],[]
   for k in range(1,5):
    t=[u*pow(x,k,p)%p for u,x in zip(s,x)]
    for j in range(2):
     A.append([t[i]*r[j]%p for (i,_),r in zip(ker,Z)])
     B.append(-sum(zi*r[j]for r,zi in zip(D,t))%p)
   if solve(A,B,len(ker)) is None:continue
   C['actual weighted fifth grade']+=1
   for u in range(p):
    h=x[-1];v=(-h*h*I(2)-2*u*h*I(3))%p
    pp=[s*(x**3+u*x*x+v*x)%p for x,s in zip(x,s)]
    jj=[s*(x**4*I(4)+u*x**3*I(3)+v*x*x*I(2))%p for x,s in zip(x,s)]
    AA=A[:];BB=B[:]
    for j in range(9):
     AA.append([pp[i]*r[j]%p if i>j else 0 for i,r in ker])
     BB.append((jj[j]-sum(pp[i]*r[j]for i,r in enumerate(base)if i>j))%p)
    S=solve(AA,BB,len(ker))
    if S is None:continue
    C['actual forward cubic']+=1
    L=[r[:]for r in base]
    for (i,r),t in zip(ker,S[0]):L[i]=[(a+t*b)%p for a,b in zip(L[i],r)]
    ans=lift_to_full_tableau(x,w,s,L,u,v,W[1])
    if ans is None or ans['next_failure'] is None:continue
    C['actual full literal']+=1
    ans['ghost_reverse_index']=ghost
    ans['actual_normalized_defects']=R
    out=f'F13-zero-score-repeated-{kind}.json'
    Path(out).write_text(json.dumps(ans,indent=2)+'\n')
    print('FOUND GENUINE F13 ORDER TEN',out,dict(C),flush=True)
    return True

def search_common(U,rem,loc,data,mask,used,C,y,R,nn,g,MODEL,STEP,cl,kind,ready=lambda z:z is not None):
 idx=len(y);C[idx]+=1
 if idx==10:
  if ready(cl):return terminal(y,R,loc,C,kind,mask)
  return
 for z,o in variant(nn,rem,None,g,used):
  for rr,row,cd in STEP(U,idx,z,o,cl):
   if not o and not any(rr[1:]) and sum(rem[t]>(t==z)for t in V)>=2:continue
   info=receipt(y,R,row,z,rr)
   m=mask if rem[z]>1 else cut(mask,z,data[z]+[info])
   if not m:continue
   y.append(z);R.append(rr);data[z].append(info);loc.append(row);rem[z]-=1
   V0=[list(c)+[t]for c,t in zip(U,MODEL(z,rr))]
   if search_common(V0,rem,loc,data,m,used or not o,C,y,R,nn,g,MODEL,STEP,cd,kind,ready):return True
   y.pop();R.pop();data[z].pop();loc.pop();rem[z]+=1
