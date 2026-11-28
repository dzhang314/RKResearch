"""A real unscored ordinary high singleton; no division by its weight."""
from core import *
from scalar import points,gammas
from importlib.util import spec_from_file_location,module_from_spec
from collections import Counter
HERE=Path(__file__).resolve().parent
def fixtures():
 for index,W in enumerate(points(7)):
  g=next((k for k,r in W.items()if not r),None)
  if g is not None:
   V=[k for k,r in W.items()if r and k not in (0,1)]
   G=gammas([*V,g])
   assert len(V)==5
   yield index,W,V,g,G
def insert(xs,j,x):return xs[:j]+[x]+xs[j:]

def pay_lit(A,b):
 path=HERE/'forward'/'chart.py'
 if not path.exists():path=HERE.parent/'erk10-fifteen-17-power'/'chart.py'
 s=spec_from_file_location('indep_rooted',path)
 z=module_from_spec(s);s.loader.exec_module(z)
 d=z.actual(dict(mod=p,a=A,b=b))
 return d

def lift_to_full_tableau(x,w,s,L,u,v,oldW):
 # Use diagonal s with value 1 at the unscored row. All ten entries are units.
 P=lambda x:(x**3+u*x*x+v*x)%p
 B=[[s[9-j]*L[9-j][9-i]*I(s[9-i])%p for j in range(i)]for i in range(10)]
 X=x[::-1]
 assert all(dot(row,[P(z)for z in X])==(x**4*I(4)+u*x**3*I(3)+v*x*x*I(2))%p for row,x in zip(B,X))
 for c in range(1,p):
  if not P(c):continue
  den=(3*c*c+2*c*u+2*v)%p
  t=c*v*I(den)%p if den else next(j for j in range(1,p)if j!=c)if not v else 0
  if t and t!=c:break
 else:return None
 r=next(q for q in range(1,p)if q not in (c,t));e=1
 Vs=c*c*I(2*e)%p
 al=t*t*(3*c-2*t)*I(c**3)%p
 be=P(r)*I(P(c))%p
 js=(t*t-al*Vs)*I(2*c)%p
 B1=(r*r*I(2)-be*Vs*e)%p
 B2=(r**3*I(3)-be*Vs*2*e*c*I(3))%p
 qs=(t*B1-B2)*I(c*(t-c))%p
 qp=(B2-c*B1)*I(t*(t-c))%p
 A=[[],[e],[(c-Vs)%p,Vs],[(t-al*Vs-js)%p,al*Vs%p,js],[(r-be*Vs-qs-qp)%p,be*Vs%p,qs,qp]]
 Q=[[1,0,0],[1-al,t-al*c,t*t-al*c*c],[1-be,r-be*c,r*r-be*c*c]]
 read=[[1,0,0],[0,0,0],[0,-al,-be],[0,1,0],[0,0,1]]
 Pi=[mv.solveUni(Q,z)for z in read]
 for i,x in enumerate(X):
  taps=[(x**(k+1)*I(k+1)-dot(B[i],[pow(y,k,p)for y in X]))%p for k in range(3)]
  A.append([dot(r,taps)for r in Pi]+B[i])
 b=[oldW,0,0,0,0]+list(w[::-1])
 assert len(A)==len(b)==15 and all(len(row)==i for i,row in enumerate(A))
 assert all(sum(row)%p==x for row,x in zip(A,[0,e,c,t,r]+X))
 d=pay_lit(A,b)
 return dict(mod=p,A=A,b=b,clocks=[0,e,c,t,r]+X,reverse_y=[(1-z)%p for z in X[::-1]],lower_model=[0,v,u,1],next_failure=d,reverse_L=L)

def terminal(W,V,G,g,y,R,loc,Ls,dir_,ghost_rhs,book,kind):
 """Live profiles are complete; reinsert the actual zero source in all ten places."""
 book['complete nine live rows']+=1
 n=len(y);assert n==9 and g not in y
 ix=[[i for i,z in enumerate(y)if z==u]for u in V]
 PS=[pool(W[u],tuple(R[i]for i in ij))for u,ij in zip(V,ix)]
 for lam in Ls:
  poss=[[w for w,t in s if t==lam*G[u]%p]for u,s in zip(V,PS)]
  assert all(poss)
  rg=lam*G[g]%p
  a=ghost_rhs(rg,dir_)
  for j in range(1,n+1):
   mp=[model[:]for model in ghost_rhs(None,dir_)[:j]]
   z=solve(list(zip(*mp)),a,j)
   if z is None:continue
   book['legal physical ghost placements']+=1
   Y=insert(y,j,g);X=[(1-z)%p for z in Y]
   R4=insert([r[-1]for r in R],j,rg)
   B=[];K=[]
   for i,mat in enumerate(loc):
    base,ker=mat
    if i>=j:
     q=len(B);assert q==i+1
     bb=insert(base,j,0);kk=[insert(v,j,0)for v in ker]
     zz=[int(k==j)for k in range(q)]
     B.append(bb)
     K.extend((q,v)for v in [*kk,zz])
    else:
     B.append(base);K.extend((i,v)for v in ker)
    if i+1==j and j<n:
     B.append(z[0]);K.extend((j,v)for v in z[1])
   if j==n:
    B.append(z[0]);K.extend((j,v)for v in z[1])
   assert all(len(c)==i for i,c in enumerate(B))
   Y4=[(u**4%p if i!=j else 0)for i,u in enumerate(Y)]
   Y5=[(u**5*I(5)%p if i!=j else 0)for i,u in enumerate(Y)]
   bd=[((dot(row,Y4)-Y5[i])%p,dot(row,R4))for i,row in enumerate(B)]
   kd=[(dot(row,Y4),dot(row,R4))for i,row in K]
   for ss in product(*poss):
    wlo=[W[0]]+[0]*(n-1)
    for ij,r in zip(ix,ss):
     for i,s in zip(ij,r):wlo[i]=s
    w=insert(wlo,j,0);s=insert(wlo,j,1)
    assert all(s) and w.count(0)==1
    E,T=[],[]
    for ell in range(1,5):
     q=[s0*pow(x,ell,p)%p for x,s0 in zip(X,s)]
     for c in range(2):
      E.append([q[i]*r[c]%p for (i,_),r in zip(K,kd)])
      T.append(-sum(q[i]*r[c]for i,r in enumerate(bd))%p)
    if solve(E,T,len(K))is None:continue
    book['actual weighted grade5']+=1
    for u in range(p):
     x=X[-1];v=(-x*x*I(2)-2*u*x*I(3))%p
     C0=[s*(x**3+u*x*x+v*x)%p for s,x in zip(s,X)]
     C1=[s*(x**4*I(4)+u*x**3*I(3)+v*x*x*I(2))%p for s,x in zip(s,X)]
     Q=E[:];R1=T[:]
     for i in range(9):
      Q.append([C0[j]*row[i]%p if j>i else 0 for j,row in K])
      R1.append((C1[i]-sum(C0[j]*row[i]for j,row in enumerate(B)if j>i))%p)
     z=solve(Q,R1,len(K))
     if z is None:continue
     book['actual forward cubic']+=1
     LL=[r[:]for r in B]
     for (i,r),h in zip(K,z[0]):LL[i]=[(x+h*y)%p for x,y in zip(LL[i],r)]
     ans=lift_to_full_tableau(X,w,s,LL,u,v,W[1])
     if ans is None or ans['next_failure'] is None:continue
     ans['reverse_ghost_index']=j;ans['reverse_ghost_y']=g;ans['grade4_leak_scale']=lam
     ans['ghost_last_read']=rg
     out=f'ghost-singleton-{kind}-F13.json'
     Path(out).write_text(json.dumps(ans,indent=2)+'\n')
     print('ACTUAL F13 ORDER TEN',out,'counts',dict(book),flush=True)
     return True
