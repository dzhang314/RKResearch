"""Original repeated-literal-W interpolation over the quadratic field and complete source Segre shape."""
from pathlib import Path
import sys
from importlib.machinery import SourceFileLoader
from flint import *
R=Path(__file__).resolve().parent.parent;fiber=SourceFileLoader('fiber',str(R/'sdirk-eight-depth-nine-source-rank-loss-impossible/certify.py')).load_module();prev=fiber.prev;s=prev.source
Z=fmpz_poly
def shape():
 C=fmpz_mpoly_ctx.get(('g','v','u'));g,v,u=C.gens();q,_=s.core(g,u,v);h=g**4*u**3*(u-1)**2*(u-2)*v**3*(v-1)**2*(v-2);q=[z//h for z in q];S,r=divmod(q[0]*q[3]-q[1]*q[2],h);assert r.is_zero();W=s.o.integral(s.o.N(s.o.N(s.o.head(g,u),g),g),s.o.N(s.o.head(g,v),g))
 def group(z):
  z=z%(u*u-2*u-1);z=z//z.content();D=z.to_dict();n=z.degrees()[1];return [[Z([D.get((i,j,k),0)for i in range(z.degrees()[0]+1)])for j in range(n+1)]for k in (0,1)]
 return group(W),group(S)
def calc(w,s):
 weights,F=prev.weights(21);vs=[]
 for g in range(-126,127):
  (wa,wb),(sa,sb)=[tuple(Z([f(g)for f in k])for k in u)for u in (w,s)]
  rs=[(0,0)]*4
  for y,(m,n)in enumerate(weights):
   ww=wa+y*wb;ss=sa+y*sb;sp=ss.derivative()
   for t in range(4):
    z=prev.padded(ww,ss+t*sp,m=3,n=18);A,B=rs[t];rs[t]=A+m*z,B+n*z
  assert all(a%F==0 and b%F==0 for a,b in rs);vs.append([(a//F,b//F)for a,b in rs])
 return [tuple(prev.interp([z[t][j]for z in vs],-126)for j in range(2))for t in range(4)]
