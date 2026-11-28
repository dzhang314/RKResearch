"""One high x=0 row with a live weight, including its full normalized primitive columns."""
from ghost_core import *

def terminal_hidden(W,V,G,y,R,loc,Lam,C,kind):
 C['ten true short rows']+=1
 n=len(y);assert n==10 and y.count(1)==1
 ix=[[i for i,z in enumerate(y)if z==u]for u in V]
 j=y.index(1)
 pools=[pool(W[u],tuple(R[i]for i in ij))for u,ij in zip(V,ix)]
 x=[(1-z)%p for z in y]
 X=next(z for z in reversed(x)if z)
 base=[row[0]for row in loc]
 ker=[(i,u)for i,row in enumerate(loc)for u in row[1]]
 R4=[r[-1]for r in R]
 T4=[z**4%p for z in y]
 b0=[((dot(r,T4)-y[i]**5*I(5))%p,dot(r,R4))for i,r in enumerate(base)]
 b1=[(dot(r,T4),dot(r,R4))for i,r in ker]
 for lam in Lam:
  poss=[[w for w,t in v if t==lam*G[u]%p]for u,v in zip(V,pools)]
  assert all(poss)
  for vals in product(*poss):
   w=[W[0]]+[0]*(n-1)
   for ij,wy in zip(ix,vals):
    for i,a in zip(ij,wy):w[i]=a
   w[j]=1
   A,B=[],[]
   # x[j]=0 drops this coefficient from all grade-five output tests,
   # but not its actual predecessor column inside the dot products.
   for k in range(1,5):
    q=[s*pow(z,k,p)%p for s,z in zip(w,x)]
    for t in range(2):
     A.append([q[i]*s[t]%p for (i,_),s in zip(ker,b1)])
     B.append(-sum(s*r[t]for s,r in zip(q,b0))%p)
   if solve(A,B,len(ker)) is None:continue
   C['balanced grade5']+=1
   for u in range(p):
    v=(-X*X*I(2)-2*u*X*I(3))%p
    EV=[s*(z**3+u*z*z+v*z)%p for s,z in zip(w,x)]
    EJ=[s*(z**4*I(4)+u*z**3*I(3)+v*z*z*I(2))%p for s,z in zip(w,x)]
    A0=A[:];B0=B[:]
    for i in range(9):
     A0.append([EV[j]*k[i]%p if j>i else 0 for j,k in ker])
     B0.append((EJ[i]-sum(EV[j]*t[i]for j,t in enumerate(base)if j>i))%p)
    z=solve(A0,B0,len(ker))
    if z is None:continue
    C['forward cubic']+=1
    L=[r[:]for r in base]
    for (i,a),t in zip(ker,z[0]):L[i]=[(x+t*y)%p for x,y in zip(L[i],a)]
    # P(0)=JP(0)=0 makes both grade5 and forward equations independent of
    # the hidden row's own score; its actual positive nominal columns exist.
    for wp in S1:
     w[j]=wp
     t=lift_to_full_tableau(x,w,w,L,u,v,(W[1]-wp)%p)
     if t is None:continue
     if t['next_failure'] is None:continue
     C['independent all trees']+=1
     t['forward_zero_reverse_index']=j
     t['forward_zero_score']=wp
     t['defect_ratios']=R
     t['grade4_scale']=lam
     out=f'live-zero-clock-{kind}-F13.json'
     Path(out).write_text(json.dumps(t,indent=2)+'\n')
     print('ACTUAL F13 ORDER TEN',out,'counts',dict(C),flush=True)
     return True
