"""Compute the twelve original entries of each chart twice, first by literal
shifted order words and then by the independent divided-power pairing.
The sole common factor of the three gates is a power of the strict diagonal."""
from pathlib import Path
from itertools import product
from importlib.util import spec_from_file_location,module_from_spec
from flint import fmpq_poly as Q,fmpq
r=Path(__file__).resolve().parent
other=r.parent/'sdirk-eight-depth-nine-no-vertical-ends/pencil.py'
s=spec_from_file_location('old_vertical',other);old=module_from_spec(s);s.loader.exec_module(old)
g=Q([0,1]);one=Q([1])
def m(z):return ('m',z)
def n():return ('h',g)
def profile(w):
 p=[one]
 for k,t in w:
  q=[-t*c for c in p]+[Q()]
  for j,c in enumerate(p):q[j+1]+=c*(fmpq(1,j+1)if k=='h'else 1)
  p=q
 return sum((c*fmpq(1,j+1)for j,c in enumerate(p)),Q())
def columns(x):
 t=x*g;beta=g*g+2*g*t-t*t;sl=g*g*(3*t-2*g);ff=4*t*g*g-beta*(2*g-t)
 return [[(sl,[n(),m(g+t),n()]),(-ff,[n(),n(),n()])],[(one,[m(g),m(g+t),m(g+2*t)])]]
def rows(y):
 t=y*g;beta=g*g+2*g*t-t*t;sl=g*g*(3*t-2*g);ff=4*t*g*g-beta*(2*g-t)
 return [[(-sl,[n(),m(1-g-t),n()]),(-ff,[n(),n(),n()])],[(one,[m(1-g),m(1-g-t),m(1-g-2*t)])]]
def matrices(x,y):
 e=columns(x);o=rows(y)
 def table(mid):
  return [[sum((40320*v*c*profile(w+mid+k)for c,w in e[j]for v,k in o[i]),Q())
     for j in range(2)]for i in range(2)]
 return table([]),table([m(0)]),table([n()])
def det(a):return a[0][0]*a[1][1]-a[0][1]*a[1][0]
def mixed(a,t):return a[0][0]*t[1][1]+t[0][0]*a[1][1]-a[0][1]*t[1][0]-t[0][1]*a[1][0]
def solve(x,y):
 b,k,t=matrices(x,y)
 e=[det(t),mixed(b,t),mixed(k,t)]
 oe,om=old.build(old.X,x,y)
 scale=-(g**6)*fmpq(1,4)
 for i,o in enumerate(om):
  for a,j in product(range(2),repeat=2):
   m0=[b,k,t][i][a][j]
   s0=(g**3/2 if a==0 else -1)*(g**3/2 if j==0 else 1)
   assert m0==Q(o[a][j])*s0,(x,y,i,a,j)
 assert e==[Q(a)*scale for a in oe]
 d,A,B=e[0].xgcd(e[1]);co=[A,B]
 assert e[0]*co[0]+e[1]*co[1]==d and d.gcd(e[2])==d
 assert d==g**(6+x+y) and all(q.degree()>=0 for q in e)
 print('original ratios',x,y,'gate degrees',[v.degree()for v in e],'exact monic gcd g^',d.degree(),
    '; 12 original entries match reflected divided-power input; first two gates alone give the full Bezout identity.')
 return b,k,t,e,co,d
if __name__=='__main__':
 for x,y in product([1,2],repeat=2):solve(x,y)
