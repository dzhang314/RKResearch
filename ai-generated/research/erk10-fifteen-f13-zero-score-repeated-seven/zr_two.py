"""Two supported grade-two labels, with one genuinely unscored physical copy."""
from zr_core import *
from itertools import permutations

def calib(a,b,qa,qb,o):
 S=(o*b*b*I(2)+qb)%p
 H={a:0,b:-a*S*I(2)*I(qb)%p}
 G={a:2*a*I(3)%p,b:(a*S-o*b**3*I(3))*I(qb)%p}
 J={a:a*a*I(2)%p,b:(a*a*S-o*b**4*I(4))*I(qb)%p}
 N={a:0,b:a*H[b]%p}
 return G,H,J,N

def form(C,y,o,q,j,n):
 G,H,J,N=C
 value=lambda Z:Z.get(y,0)*q
 return [o*y,(o*y*y*I(2)+q)%p,(o*y**3*I(3)+value(G))%p,
         (o*y**4*I(4)+value(J)+j)%p,value(H)%p,(value(N)+n)%p]

def trial(size=None):
 C=Counter()
 for pat in counts(6,3):
  nn=dict(zip(V,pat))
  if any(nn[z]<2 for z in V if not W[z]):continue
  for ghost in V:
   if nn[ghost]<2 or size is not None and nn[ghost]!=size or (not W[ghost] and nn[ghost]<3):continue
   for a,b in permutations(V,2):
    if nn[a]<2 or nn[b]<2:continue
    qa=-a*a*I(2)%p
    for om in (1,0)if b==ghost else (1,):
     for ell in range(1,nn[a]+1-int(bool(W[a])or LEAK)):
      for qb in S1:
       T=calib(a,b,qa,qb,om)
       for y,O in leading(a,b,ell,ghost,om):
        R=[(o,qa if y0 and o else 0,0)for y0,o in zip(y,O)]
        R[-1]=(om,qb,0)
        MD=lambda z,r:model2(z,r[0],r[1])
        b0=lambda z,r:form(T,z,r[0],r[1],0,0)
        ST=prep(nn,y,R,MD,b0,ghost)
        if ST is None:continue
        def STEP(U,i,z,o,cl):
         Z=tuple(form(T,z,o,0,0,0))
         active=z in (a,b)
         newmode=LEAK or (nn[z]>=2 and (not active or nn[z]>=3))
         if cl is None:
          V0=([(1,0,0)]if active else [])+([(0,1,0),(0,0,1)]if newmode else [])
          for L,row in aff_proj(U,Z,i,[form(T,z,o,*t)for t in V0]):
           q,j,n=[sum(r*d[k]for r,d in zip(L,V0))%p for k in range(3)]
           r=j or n
           cd=(j*I(r)%p,n*I(r)%p)if r else None
           yield (o,q,r),row,cd
         else:
          V0=([(1,0,0)]if active else [])+([(0,*cl)]if newmode else [])
          for L,row in aff_proj(U,Z,i,[form(T,z,o,*t)for t in V0]):
           q=sum(r*d[0]for r,d in zip(L,V0))%p
           r=L[-1]if newmode else 0
           yield (o,q,r),row,cl
        if search_common(*ST,C,y,R,nn,ghost,MD,STEP,None,'two'):
         print('two labels, actual seed',pat,ghost,a,b,om,ell,qb,flush=True)
         return True
 print('two active; physical zero copy count',size,dict(C),flush=True)

if __name__=='__main__':
 for n in list(map(int,sys.argv[1:]))or [2,3,4,5]:
  if trial(n):break
