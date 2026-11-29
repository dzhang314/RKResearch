"""Exact rational norm and Sturm counts for the entire real gamma diagonal."""
from affine import *
def runreal():
 *_,P,_=rank_source()
 v=[[coeff(red(P*u**j),1,i) for j in range(3)] for i in range(3)]
 n=mat_minor(*v);norm=red(n*sign_t(n));assert not any(i or j or r or s for i,j,k,r,s in norm.to_dict())
 f=fmpq_poly([norm.to_dict().get((0,0,k,0,0),0) for k in range(55)])
 assert f.degree()==54 and f.gcd(f.derivative()).degree()==0
 ch=[f,f.derivative()]
 while True:
  h=-(ch[-2]%ch[-1])
  if not h:break
  # Positive rescaling keeps coefficient growth smaller without changing signs.
  ch.append(h/abs(h.leading_coefficient()))
 def v(ls):return sum(x!=y for x,y in zip(ls,ls[1:]))
 sg=lambda v:1 if v>0 else -1
 vl=v([sg(h.leading_coefficient())*(-1)**h.degree() for h in ch]);vr=v([sg(h.leading_coefficient()) for h in ch]);ct=vl-vr
 # Compute certified closed complex balls only to propose bracket labels; all
 # root counts and bracket validations below use exact rational signs.
 from flint import ctx
 ctx.prec=160
 balls=f.complex_roots();reals=sorted(float(a.real) for a,m in balls if a.imag==0)
 assert len(reals)==ct
 for den in (10**3,10**4,10**5,10**6,10**7):
  import math
  br=[math.floor(z*den) for z in reals]
  if len(set(br))==ct and all(f(Q(k,den))*f(Q(k+1,den))<0 for k in br):break
 else:raise AssertionError
 print('rational squarefree norm degree',f.degree(),'Sturm variations at infinities',vl,vr,'distinct real gamma values',ct,'strict denominator',den,'numerator starts',br)
 if args.vectors:
  ff=f*f.denom();print('ROOTVECTOR',([int(q) for q in ff.coeffs()],den,br))
if __name__=='__main__':runreal()
