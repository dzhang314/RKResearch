"""Alternative: project the older genuine three-row pencil plus two marked rows.

The conditional terminal derivative row is deliberately never built or used.
"""
from pathlib import Path
from itertools import combinations
from flint import nmod_poly,nmod_mpoly_ctx,fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx
import sys
phase=sys.argv.pop(1);assert phase in ('cubic','noncubic')
here=Path(__file__).resolve().parents[1];src=here/('sdirk-eight-silent-one-eight-reverse-live-quadratic-T-star-'+phase+'-fifth-hole');sys.path.insert(0,str(src))
if phase=='cubic':from hole_local import model,uni,pencil,mod
else:from projection import new,mr,uni,pencil,mod

def run(p,v,u):
 ys=sorted(int(y) for y,e in nmod_poly([-6,18,-9,1],p).roots()) if phase=='cubic' else [None]
 assert phase!='cubic' or len(ys)==3
 tops=pencil('star')[0];assert len(tops)==3
 if phase=='cubic':x,rows,(d2,d1)=model()
 else:
  x,z,rows=new();C=nmod_mpoly_ctx.get(('s','g'),p);m,w=[mr(a,C,p,v,u) for a in (x,z)]
 for y0 in ys:
  if phase=='cubic':N,D,L=[uni(z,p,v,u,y0) for z in (x,d2,d1)];assert N.degree()==36
  else:N=uni(m.resultant(w,0),p);assert N.degree()==160
  orders=[]
  for f,e in N.factor()[1]:
   assert e==1;K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,f.coeffs()))));P=fq_default_poly_ctx(K);g=K.gen() if f.degree()>1 else K(-int(f[0]));at=lambda f:P(list(map(int,f.coeffs())))(g)
   if phase=='cubic':y=K(y0);s=-y-at(L)/at(D)
   else:
    def ev(V):
     rr=[K(0)]*(V.degrees()[0]+1)
     for (i,j),a in V.to_dict().items():rr[i]+=int(a)*g**j
     return P(rr)
    m0,w0=map(ev,(m,w));z=m0.gcd(w0);assert z.degree()==1 and m0.degree()==6 and w0.degree()==10;s=-z[0]/z[1];y=(3*s-1)/2
   def val(F,is_shape,root):
    aa=[K(0)]*(1+(F.degrees()[3] if is_shape else 0))
    for (i,j,k,l,m),c in F.to_dict().items():
     aa[l if is_shape else 0]+=mod(c,p)*K(v)**i*K(u)**j*g**k*s**m*(1 if is_shape else root**l)
    return P(aa)
   mat=[[val(F,True,y) for F in row] for row in tops]+[[val(F,False,y) for F in row] for row in rows]
   det=lambda A,B,C:sum(((A[i]*B[j]-A[j]*B[i])*C[k] for i,j,k in ((0,1,2),(1,2,0),(2,0,1))),P(0))
   ds=[det(*(mat[i] for i in I)) for I in combinations(range(5),3)];assert ds[0].degree()==3
   h=P(0)
   for z in ds:h=h.gcd(z)
   orders.append((f.degree(),h.degree()));assert h.degree()==0,(p,v,u,y0,orders)
  print('only genuine undifferentiated 5x3 pencil; ratio-grade 3; full gamma and final gcd degrees',phase,p,v,u,y0,orders,flush=True)
if __name__=='__main__':
 from flint import fmpz
 p,v,u=(32089,27162,14757) if phase=='cubic' else (65521,65340,34073)
 assert fmpz(p).is_prime() and (2*v*v-1)%p==(u**3-4*u*u-u+2)%p==0 and 4*v%p and (3*u*u-8*u-1)%p
 for sign in (v,-v):run(p,sign,u)
