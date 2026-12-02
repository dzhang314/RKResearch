"""Original simple compositum: recover both ordered generators and check irreducibility."""
from flint import fmpq_poly as P,fmpq as QQ
from flint.types._gr import gr_nf_ctx,gr_gr_poly_ctx
D8=[9088,33280,-890624,87808,10756480,-23126432,18823840,-6588344,823543]
Y=P([0,1]);A=B=P([]);c0=Y**2-2*Y-1;c1=2*Y-2
for a in reversed(D8):A,B=P([a])-c0*B,A+c1*B
N=A**2+c1*A*B+c0*B**2;assert N.degree()==16 and len(N.factor()[1])==1 and N.factor()[1][0][0].degree()==16
g,b,_=B.xgcd(N);assert g==P([1]);q0=(-A*b)%N;u0=Y-q0;assert (u0**2-2*u0-1)%N==0 and P(D8)(q0)%N==0
nf=gr_nf_ctx.new(N);xi=nf.gen()
def reb(v):
 s=nf(0)
 for c in reversed(list(v)):s=s*xi+nf(c)
 return s
q,u=reb(q0),reb(u0)
C=gr_gr_poly_ctx.new(nf);z=C.gen();zero=C(0);one=C(1)
def coef(p):
 r=[]
 while not p.is_zero():
  p,a=C.euclidean_divrem(p,z);r.append(a)
 return r
def dg(p):return len(coef(p))-1
