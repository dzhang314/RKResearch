"""Exact quadratic-base Segre pencil, first shifted faces, and primitive element fields."""
from pathlib import Path
import sys
R=Path(__file__).resolve().parent
sys.path.insert(0,str(R.parent/'sdirk-eight-depth-nine-source-previous-186-all-ranks-impossible'))
from basefield import shape,s
from flint import fmpq_poly,fmpz_poly,fmpq,fmpz_mpoly_ctx,fq_default_ctx,fmpz_mod_poly_ctx,nmod_poly
Z=fmpz_poly
from fractions import Fraction
from math import comb
from functools import lru_cache
from time import monotonic
Q=fmpq_poly
def shift_array(ab,c,deg,den=1,ord=1,at0=False):
 # t=1/g or g=t, v=c+t^ord Y, exact original pairs of polynomials in Y by t coefficient.
 n=max(z.degree()for seg in ab for z in seg);cc=fmpq(c.numerator,c.denominator);out={}
 for k,A in enumerate(ab):
  for j,p in enumerate(A):
   for i,z in enumerate(p):
    if not z:continue
    for b in range(j+1):
     cs=z*comb(j,b)*cc**(j-b)
     if not cs:continue
     t=(i if at0 else n-i)*den+b*ord;rr=out.setdefault(t,[{},{}])[k];rr[b]=rr.get(b,0)+cs
 out={t:tuple(Q([r.get(i,0)for i in range(max(r,default=-1)+1)])for r in a)for t,a in out.items()};out={t:ab for t,ab in out.items()if any(not z.is_zero()for z in ab)};mv=min(out);return n,{t-mv:a for t,a in out.items()},mv
def primitive_faces(poly):
 A,B=poly;y=Q([0,1])
 for h in range(1,11):
  x=y;H=Q([-h]);a,b=Q([]),Q([])
  for l in range(max(A.degree(),B.degree()),-1,-1):
   a,b=a*x+b*H+A[l],a*H+b*(x+2*H)+B[l]
  norm=a*a+2*a*b-b*b;G=norm.numer()
  if G.gcd(G.derivative()).degree()==0 and G.degree()==2*max(A.degree(),B.degree()):break
 else:raise ValueError('nonsquarefree face')
 res=[]
 for z,k in G.factor()[1]:
  M=Q(z);va,vb=a%M,b%M;one,i,_=vb.xgcd(M);assert one==1;U=(-va*i)%M;Y=(y-h*U)%M;assert (U*U-2*U-1)%M==0;res.append((z,U,Y))
 return h,res
