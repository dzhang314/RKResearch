#!/usr/bin/env python3
"""A finite exact valuation ledger for the selected Q13 homomorphism."""
from fractions import Fraction as F
from pathlib import Path
import sys,json
P=13
def v(a):
 a=F(a)
 if not a:return 999999999
 n=abs(a.numerator); d=a.denominator; k=0
 while n%P==0:n//=P;k+=1
 while d%P==0:d//=P;k-=1
 return k
def mod(a,n):
 a=F(a);m=P**n
 return a.numerator*pow(a.denominator,-1,m)%m
def val(C,x):
 s=F(0)
 for a in reversed(C):s=s*x+a
 return s
def tv(cs,x,d,a):
 return val([val([val(g,x)for g in q],d)for q in cs],a)
def read(A):return [read(x)for x in A] if isinstance(A,list)else F(A)
def coeffs(A):
 return [x for y in A for x in coeffs(y)]if isinstance(A,list) else [A]
def lift(A,a,n):
 for j in range(1,n):
  z=[a+r*P**j for r in range(P)if mod(val(A,a+r*P**j),j+1)==0]
  assert len(z)==1
  a=z[0]
 return a
def sqrt_unit(x,k):
 assert v(x)==0
 u=next(u for u in range(1,P)if mod(x-u*u,1)==0)
 return lift([-x,0,1],u,k)
def get_quotient(C,r,n):
 q0,q1=([F(z)for z in q]for q in C)
 q0,q1=val(q0,r),val(q1,r)
 assert min(v(q0),v(q1))>=0
 D=q1*q1-4*q0
 u=sqrt_unit(D,n)
 roots=[mod((-q1+s*u)/2,n)for s in (1,-1)]
 return roots,mod(D,1),(mod(q0,1),mod(q1,1))
def main():
 B=json.loads(Path(sys.argv[1]).read_text())
 Z={k:read(B[k])for k in ("A","b","clocks","normalized_order11_bush_defect")}
 R=read(B["relations"]["R"])
 G=read(B["relations"]["g"])
 A=read(B["relations"]["a"])
 assert len(R)==4 and len(G)==3 and len(A)==3 and R[-1]==1
 assert all(x==0 for U in A for x in U[1])
 assert G[-1]==[1,0,0] and A[-1][0]==[1,0,0]
 R,G,A=R[:-1],G[:-1],[q[0]for q in A[:-1]]
 assert v(R[0])>0 and v(R[1])==0 and min(map(v,R))>=0
 m=min(v(x)for x in coeffs(list(Z.values())))
 N=6-min(m,0)
 loss=-min(0,*(v(x)for x in coeffs([G,A])))
 r=lift(R+[F(1)],0,N+loss)
 dd,s0,g0=get_quotient(G,r,N)
 aa,s1,a0=get_quotient(A,r,N)
 print("outer, inner, head monic polynomial residues; root precision",
       [mod(x,1)for x in R],g0,a0, "N",N,"tau N",N+loss)
 print("tau residue",r,"quadratic discr residues",s0,s1)
 for i,d in enumerate(dd):
  for j,a in enumerate(aa):
   out=[tv(r0,r,d,a)for r0 in coeff_entries(Z)]
   vals=[v(x)for x in out]
   # Either a valuation <6 is exact or the entry is proven integral.
   assert N+m>=6
   ndx=[k for k,z in enumerate(vals[:-1])if z<0]
   bush=vals[-1]
   assert bush<N+m
   print("ordering",i,j,"negative tableau/clocks entries",len(ndx),
         "minimum",min(vals[:-1]),
         "bush valuation",bush,"unit",mod(out[-1]/F(13)**bush,1))
def coeff_entries(Z):
 return [a for row in Z["A"] for a in row]+Z["b"]+Z["clocks"]+[Z["normalized_order11_bush_defect"]]
if __name__=="__main__":main()
