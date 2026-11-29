"""Univariate fourth-clock determinants for proper subloci, independent
of the source geometry.  Inputs are Fp[s,z] polynomials from either replay."""
from flint import nmod_poly
from hashlib import sha256
from itertools import combinations
def checks(p,vv,fac):
 h,j,k,l=vv;P=lambda x:nmod_poly(x,p);X=h.context()
 def c(f,i):return P([int(f.to_dict().get((j,i),0)) for j in range(f.degrees()[0]+1)])
 def un(f):return c(f,0)
 a=[c(h,k) for k in range(3,-1,-1)];b=[c(j,k) for k in range(4,-1,-1)]
 mat=[[P([])]*i+a+[P([])]*(3-i) for i in range(4)]+[[P([])]*i+b+[P([])]*(2-i) for i in range(3)]
 def det(rows):
  st={0:P([1])}
  for row in rows:
   nn={}
   for mask,v in st.items():
    for i,w in enumerate(row):
     if w and not mask&(1<<i):
      z=mask|1<<i;nn[z]=nn.get(z,P([]))+(-1)**((mask>>(i+1)).bit_count())*(v*w)
   st=nn
  return st.get((1<<len(rows))-1,P([]))
 for i,ff in enumerate(fac):
  f=un(ff)
  if i<3:
   for m in range(7):
    for n in range(7):
     v=det([[z for jj,z in enumerate(row) if jj!=n] for ii,row in enumerate(mat) if ii!=m])
     if f.gcd(v)==1:break
    if f.gcd(v)==1:break
   else:raise AssertionError('no single cofactor')
   info=('remove row and column',m,n)
  else:
   for n in range(1,20):
    w=j+n*k+n*n*l;assert w.degrees()[1]==4 and h.degrees()[1]==3
    v=un(h.resultant(w,1))
    if f.gcd(v)==1:break
   else:raise AssertionError('rank mixing failed')
   info=('full four-row companion mix',n)
  b0=v%f;d,U,V=f.xgcd(b0);assert d==1 and f*U+b0*V==1
  seq=[[int(z) for z in v.coeffs()] for v in (f,b0,U,V)]
  digest=sha256((';'.join(','.join(map(str,z)) for z in seq)).encode()).hexdigest()
  print('degree-preserving component check',p,i,info,'degrees',f.degree(),v.degree(),'first LC',f.leading_coefficient(),'Bezout',digest,flush=True)
  yield seq
