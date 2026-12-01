"""Independent sign-free integer moment and both literal donor assignments."""
from fractions import Fraction as Q
from math import prod
from itertools import permutations
from pathlib import Path
import json
D=Path(__file__).resolve().parent;f=json.loads((D.parent/'sdirk-eight-depth-eight-long-ordinary-finite-diagonals/factors.json').read_text())['factors']['D42'];s=sum((-1)**sum(i>j for k,i in enumerate(v)for j in v[k+1:])*prod(Q(1,i+j+1)for i,j in enumerate(v))for v in permutations(range(4)));assert s*6048000==1
for p,v in ((151,47),(383,138),(1009,571),(1031,474)):
 values=[]
 for z in (v,2-v):
  assert (z*z-2*z-1)%p==0;g=pow(2+z,-1,p);assert (g*(1+z)-(1-g))%p==0 and (7*g*g-6*g+1)%p==0
  w=sum(int(c)*pow(g,i,p)*pow(v,j,p)for i,j,c in f)%p;assert w;values.append((g,w))
 print('literal two donor/sink collision assignments',p,v,values)
print('independent Hilbert determinant',s)
