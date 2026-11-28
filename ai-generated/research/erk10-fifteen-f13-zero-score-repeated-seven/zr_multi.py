"""Three/four active label constructor: interpolate the third clock from actual reads."""
from zr_core import *
from zr_two import calib
from itertools import combinations,permutations

def lin(a,b,G,y):return (G[a]+(G[b]-G[a])*(y-a)*I(b-a))%p
def quad(a,b,c,G,y):
 return ( G[a]*(y-b)*(y-c)*I((a-b)*(a-c))+
          G[b]*(y-a)*(y-c)*I((b-a)*(b-c))+
          G[c]*(y-a)*(y-b)*I((c-a)*(c-b)) )%p

def trial(na,size=None):
 C=Counter()
 for pat in counts(6,3):
  nn=dict(zip(V,pat))
  if any(nn[z]<2 for z in V if not W[z]):continue
  pp=[z for z in V if nn[z]>=2]
  if len(pp)<na:continue
  for ghost in pp:
   if size is not None and nn[ghost]!=size or (not W[ghost] and nn[ghost]<3):continue
   for ac in combinations(pp,na):
    for a,b in permutations(ac,2):
     qa=-a*a*I(2)%p
     for om in (1,0)if b==ghost else (1,):
      for ell in range(1,nn[a]+1-int(bool(W[a])or LEAK)):
       for qb in S1:
        Gw,Hw,Jw,Nw=calib(a,b,qa,qb,om)
        def rhs(y,o,q,j,n):
         return [o*y,(o*y*y*I(2)+q)%p,(o*y**3*I(3)+lin(a,b,Gw,y)*q)%p,
          (o*y**4*I(4)+j)%p,lin(a,b,Hw,y)*q%p,n%p]
        for y,O in leading(a,b,ell,ghost,om):
         R=[(o,qa if y0 and o else 0,y0*y0*qa%p if y0 and o else 0)for y0,o in zip(y,O)]
         R[-1]=(om,qb,b*b*qb%p)
         MD=lambda z,r:model2(z,r[0],r[1])
         b0=lambda z,r:rhs(z,r[0],r[1],Jw.get(z,0)*r[1],Nw.get(z,0)*r[1])
         ST=prep(nn,y,R,MD,b0,ghost)
         if ST is None:continue
         def STEP(U,i,z,o,cl):
          Z=rhs(z,o,0,0,0)
          if z not in ac:
           row=solve(U,Z,i)
           if row is not None:yield (o,0,0),row,cl
           return
          if cl is not None or z in (a,b):
           if cl is None:J,N=Jw[z],Nw[z]
           else:
            c,j,n=cl
            J=quad(a,b,c,{**Jw,c:j},z);N=quad(a,b,c,{**Nw,c:n},z)
           for (q,),row in aff_proj(U,Z,i,[rhs(z,o,1,J,N)]):
            if nn[z]==2 and not q:continue
            yield (o,q,z*z*q%p),row,cl
          else:
           if nn[z]>2:
            row=solve(U,Z,i)
            if row is not None:yield (o,0,0),row,None
           for (q,j,n),row in aff_proj(U,Z,i,[rhs(z,o,1,0,0),rhs(z,o,0,1,0),rhs(z,o,0,0,1)]):
            if not q:continue
            yield (o,q,z*z*q%p),row,(z,j*I(q)%p,n*I(q)%p)
         if search_common(*ST,C,y,R,nn,ghost,MD,STEP,None,'multi'):
          print('multi label actual seed',na,pat,ghost,ac,a,b,om,ell,qb,flush=True)
          return True
 print('multi active',na,'physical zero copy count',size,dict(C),flush=True)

if __name__=='__main__':
 for n,r in ((3,2),):
  if trial(n,r):break
