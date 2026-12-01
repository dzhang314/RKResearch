import source
from nodal import algebra
from flint import nmod_mpoly_ctx
import sympy as s

def pol(p,k0):
 R,l,h,P,D,N,G=algebra()
 C=nmod_mpoly_ctx.get(('ell','h'),p)
 def mod(a):
  v=0
  for c in a.to_list():
   z=s.Rational(c)
   v=(k0*v+int(z.p)*pow(int(z.q),-1,p))%p
  return v
 def ff(f):return C.from_dict({e:mod(a) for e,a in f.items()})
 return C,list(map(ff,P)),ff(D),list(map(ff,N)),list(map(ff,G))
