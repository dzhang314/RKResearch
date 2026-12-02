"""Direct six-by-six determinant expansion, norm, and original-field saturation. No reconstructed determinant is an input."""
from field import *
from bridge import pp,mon,rem,d0
def reduce(f,p,q):
 return NP([sum(int(a.p)*pow(int(a.q),-1,p)*pow(q,j,p)for j,a in enumerate(t))%p for t in f],p)
def main():
 rows,Z=original();B=o.initial()[0][1][2];b=mon(unpack(B.n));assert len(b)==5;ds=[]
 for i,t in enumerate(dets(rows,Z)):
  n=t.norm();assert n;v=unpack(n.n);deg=len(v)-1
  for _ in range(8):
   v,r=rem(v,b);assert not r
  print('true determinant',i,'norm numerator and denominator degrees',deg,sum((len(ws[k])-1)*a for k,a in n.f),'original quotient degree',len(v)-1,flush=True)
  ds.append(v)
 assert [len(f)-1 for f in ds]==[55,67,55,65,63]
 for p,q in ((65537,3669),(786433,744278)):
  assert not NP(d0,p)(q)and NP(d0,p).derivative()(q);v=[reduce(f,p,q)for f in ds];assert [x.degree()for x in v]==[len(f)-1 for f in ds];g=v[0]
  for f in v[1:]:g=g.gcd(f)
  assert g.is_one()
  print('degree-preserving original five-polynomial gcd',p,q,'full five leading coefficients nonzero; gcd 1')
if __name__=='__main__':main()
