from pathlib import Path
import sys,itertools
RR=Path(__file__).resolve().parent.parent;sys.path.insert(0,str(RR/'sdirk-eight-one-front-coprime-linear-fifth-star-rear-excluded'))
from geometry import raw,coeffn,polval,mulplain
from flint import nmod_mpoly_ctx,nmod_poly
from time import monotonic
def geom(p,v):
 E,q0,q1,_,_,ds=raw();C=nmod_mpoly_ctx.get(('u','g','s'),p);u,g,s=C.gens();x=1-g;y=(3*s-1)*pow(2,-1,p);a=(2+2*v)%p;d=x-2*g*u;c=x-g*u;L=[1,-20,90,-140,70];leg=lambda z:polval(L,z);one=C.constant(1);o=one-1
 def comp(z):
  return sum((int(w.p)*pow(int(w.q),-1,p)*pow(v,t,p)*s**i*g**k for (j,i,k,n,t),w in z.to_dict().items()),o)
 E,q0,q1=map(comp,(E,q0,q1));q0*=g;q=lambda z:q0+q1*z;k=1+2*u-u*u;H=-2+u+4*u*u-u**3;J=4*u**3-12*u*u+3*u+2
 def divide(z,h):q0,r=divmod(z,h);assert not r;return q0
 T=divide(H*leg(d)*q(c)*q(x)+2*J*leg(c)*q(d)*q(x)-k*J*leg(x)*q(c)*q(d),u*u)
 ML=nmod_poly(L,p);ML=ML/ML.leading_coefficient();lm=list(map(int,ML.coeffs()));W=nmod_poly([sum(lm[j]*pow(j-i,-1,p) for j in range(i+1,5)) for i in range(4)],p);_,wi,_=W.xgcd(ML)
 def rem(z):
  z=z.copy()
  for j in range(len(z)-1,3,-1):
   h=z[j]
   for i in range(4):z[j-4+i]-=lm[i]*h
  return (z+[o]*4)[:4]
 A=k*leg(x)*q(c);B=leg(c)*q(x);rho=[-c*A+x*B,A-B]
 pegs=[g*a,g*s,g*y,x,c,d];G=[one]
 for z in pegs:G=mulplain(G,[-z,one])
 V=rem(mulplain(mulplain(rho,mulplain([q0,q1],[q0,q1])),list(map(int,wi.coeffs()))));M=[rem([o]*j+G) for j in range(3)]+[V]
 def m(i,j,a,b):return M[a][i]*M[b][j]-M[a][j]*M[b][i]
 F=o
 for i,j in itertools.combinations(range(4),2):
  a,b=[k for k in range(4) if k not in (i,j)];F+=(-1)**(i+j+1)*m(0,1,i,j)*m(2,3,a,b)
 F=divide(divide(F,u),leg(x));print('linear full arithmetic source grades',p,v,E.degrees(),T.degrees(),F.degrees(),flush=True)
 return E,T,F,(q0,q1,pegs)
