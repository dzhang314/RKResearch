from arith import *
from flint import fmpz_mpoly_ctx,fmpz_poly as ZP,fmpq
from math import lcm,factorial
from time import monotonic
def base(P):
 d={}
 for j,c in enumerate(P.c):
  for v,q in enumerate((c.a,c.b/2)):
   for i,a in enumerate(q.coeffs()):
    if a:d[i,j,v]=a
 den=lcm(*(int(a.q) for a in d.values()));return den,{k:int(a.p)*(den//int(a.q)) for k,a in d.items()}
def lift(d,t):
 C=fmpz_mpoly_ctx.get(('u','g'));u={}
 for (i,j,v),a in d.items():u[j,i]=u.get((j,i),0)+a*(t if v else 1)
 return C.from_dict(u)
def resnum(A,B,t):
 f,h=lift(A,t),lift(B,t);assert f.degrees()[0]==5 and h.degrees()[0]==9;rr=f.resultant(h,0);return ZP([int(rr.to_dict().get((0,i),0)) for i in range(rr.degrees()[1]+1)])
def original():
 T,F,*_=get();d,A=base(T);e,B=base(F);caps=14;vals=[]
 for i in range(caps+1):
  start=monotonic();r=resnum(A,B,i);print('exact two-variable integer resultant sample',i,r.degree(),flush=True);vals.append(r)
 m=K(1);f=K(0);delta=2*V
 for k in range(len(vals)):
  f+=m*K(QP(vals[0])/factorial(k));m*=delta-k;vals=[b-a for a,b in zip(vals,vals[1:])]
 assert len(vals)==0
 assert f.a.denom()==f.b.denom()==1; r=prim(f);assert r.deg()==812
 return r
if __name__=='__main__':
 f=original();print('complete exact g elimination grades',f.deg(),flush=True)
