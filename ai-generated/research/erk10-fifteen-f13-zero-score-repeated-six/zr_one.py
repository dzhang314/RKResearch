"""One actual supported u label with a true unscored repeated copy."""
from zr_core import *

def base(a,b,y,o,q,v,j,d):
 beta=(-2+4*b*I(3*a))%p;zeta=(b*b*I(a)-2*a)%p
 return [o*y,(o*y*y*I(2)+q)%p,(o*y**3*I(3)+2*a*I(3)*q+beta*v)%p,
    (o*y**4*I(4)+a*a*I(2)*q+zeta*v+j)%p,v,d%p]

def trial(size=None):
 C=Counter()
 for pat in counts(5,4):
  nn=dict(zip(V,pat))
  repeated=[a for a in V if nn[a]>1]
  if environ.get("RK_CUBIC_PRUNE","1")=="1" and size in (4,5) and len(repeated)==1:continue # first clean singleton nominal cubic contradiction
  if environ.get("RK_CUBIC_PRUNE","1")=="1" and size in (4,5) and len(repeated)==2:
   a0,b0=repeated
   if not any((3*z*z-4*(a0+b0)*z+6*a0*b0)%p==0 for z in V if nn[z]==1):
    continue

  for ghost in V:
   if nn[ghost]<2 or size is not None and nn[ghost]!=size:continue
   for a,b in product(V,repeat=2):
    if nn[a]<2 or nn[b]<2 or (a==b and nn[a]<3):continue
    qa=-a*a*I(2)%p
    for om in (1,0)if a==b==ghost else (1,):
     for ell in range(1,nn[a]):
      for qb in range(p)if a==b else (0,):
       vb=-a*I(2)*(om*b*b*I(2)+qb)%p
       if not vb:continue
       for y,O in leading(a,b,ell,ghost,om):
        R=[(o,qa if y0 and o else 0,0,0)for y0,o in zip(y,O)]
        R[-1]=(om,qb,vb,0)
        MD=lambda z,r:model(z,r[0],r[1],r[2])
        b0=lambda z,r:base(a,b,z,r[0],r[1],r[2],0,0)
        ST=prep(nn,y,R,MD,b0,ghost)
        if ST is None:continue
        def STEP(U,i,z,o,cl):
         Z=base(a,b,z,o,0,0,0,0)
         if cl is None:
          pms=([(1,0,0,0)]if z==a else [])+([(0,1,0,0),(0,0,1,0),(0,0,0,1)]if nn[z]>1 else [])
          for L,row in aff_proj(U,Z,i,[base(a,b,z,o,*r)for r in pms]):
           q,v,j,d=[sum(u*r[k]for u,r in zip(L,pms))%p for k in range(4)]
           c=((z-b)*v%p,d,j);r=next((x for x in c if x),0)
           cl1=tuple(x*I(r)%p for x in c)if r else None
           yield (o,q,v,r),row,cl1
         else:
          e,d,j=cl
          pms=[(1,0,0)]if z==a else []
          if nn[z]>1:
           if e:pms.append((0,1,(z-b)%p))
           else:
            if z==b:pms.append((0,1,0))
            pms.append((0,0,1))
          for L,row in aff_proj(U,Z,i,[base(a,b,z,o,q,v,j*r,d*r)for q,v,r in pms]):
           q,v,r=[sum(u*c[k]for u,c in zip(L,pms))%p for k in range(3)]
           yield (o,q,v,r),row,cl
        if search_common(*ST,C,y,R,nn,ghost,MD,STEP,None,'one'):
         print('one label, actual seed',pat,ghost,a,b,om,ell,qb,flush=True)
         return True
 print('one active; physical zero copy count',size,dict(C),flush=True)

if __name__=='__main__':
 for n in list(map(int,sys.argv[1:]))or [2,3,4,5]:
  if trial(n):break
