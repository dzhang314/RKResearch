from flint import fmpz_mpoly_ctx as C,fmpz_poly,fmpq_poly,fmpq
from itertools import combinations
from math import gcd,lcm,comb
from functools import reduce
ctx=C.get(['s','m']);ss,mm=ctx.gens();one=ctx.constant(1);zero=ctx.constant(0)
def prim(f):
 g=reduce(gcd,map(int,f.coeffs()),0)
 return f//g if g>1 else f
def polys():
 c3=C.get(['x','s','m']);x,s,m=c3.gens()
 def leg(n):return [(-1)**(n-k)*comb(n,k)*comb(n+k,k)for k in range(n+1)]
 jj=[]
 for j in (5,6,7):
  co=[(i+1)*oo for i,oo in enumerate(leg(j+1)[1:])];g=reduce(gcd,co);jj.append([t//g for t in co])
 def ev(pp,t):return sum((cc*t**k for k,cc in enumerate(pp)),c3.constant(0))
 jx,js,jm=([ev(v,t)for v in jj]for t in (x,s,m))
 H=sum((jx[i]*(js[(i+1)%3]*jm[(i+2)%3]-js[(i+2)%3]*jm[(i+1)%3])for i in range(3)),c3.constant(0))
 tr=prim(H//((x-s)*(x-m)*(s-m)))
 p=[ctx.from_dict({(a,b):v for (j,a,b),v in tr.to_dict().items()if j==k})for k in range(6)]
 xv=fmpq_poly([0,1]);V=xv**2-xv+fmpq(1,5);rr=[divmod((5*xv-3)*xv**i,V)[1]for i in range(6)]
 den=reduce(lcm,[int(v.denominator)for f in rr for v in f.coeffs()],1);a=[sum((p[i]*ss**i*int(den*rr[i][j])for i in range(6)),zero)for j in (0,1)]
 F=prim(5*(a[0]+a[1])+den*sum((p[i]*ss**i for i in range(6)),zero))
 # normalized reverse node v -> c=1-(1-m)v. Q is relative; scale immaterial.
 pb=[sum((p[i]*comb(i,j)for i in range(j,6)),zero)*(mm-1)**j for j in range(6)]
 qb=[a[0]*ss+a[1],a[1]*(mm-1)]
 hv=[sum((pb[j]*(420//(j-i+1))for j in range(i+1,6)),zero)for i in range(5)]
 # H = integral x [P(x)-P(z)]/(x-z); coefficient index i uses 1/(j-i+1).
 v0=[(hv[i-1]if i>0 else zero)-(hv[i]if i<5 else zero)for i in range(6)]
 cols=[([zero]*i+v0+[zero]*(3-i))for i in range(4)]+[[zero,*qb]+[zero]*6]+[[zero]*i+pb+[zero]*(3-i)for i in range(4)]
 def det(cols):
  dp={0:one}
  for j,col in enumerate(cols):
   nxt={}
   for mask,v in dp.items():
    for i,c in enumerate(col):
     if not c or mask>>i&1:continue
     u=mask|1<<i;sig=-1 if (mask>>(i+1)).bit_count()%2 else 1
     nxt[u]=nxt.get(u,zero)+sig*v*c
   dp=nxt
  return dp[(1<<len(cols))-1]
 G=prim(det(cols))
 return p,F,G
