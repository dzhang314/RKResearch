from flint import nmod_poly,nmod_mpoly_ctx
from itertools import product
from math import prod
def par(p,v,st):
 i=lambda a:pow(a,-1,p);A=(2+2*v)%p;B=(2-2*v if st else 3+4*v)%p;m=(0 if st else (1+6*v)*i(2))%p;a=(A-1)*i(2)%p;b=(B-1-m)*i(2)%p
 z=nmod_poly([0,1],p);H4=-(z**3*i(3)-z*z-(A+B)*(z*z*i(2)-z)+A*B*(z-1))*i(-4*i(3)+2*(A+B)-2*A*B)
 return A,B,m,a,b,H4
