"""Monic long division, gcd and lcm over (Q[q]/D8)[w]."""
from flint import fmpq_poly as PP,fmpq as Q
D=[9088,33280,-890624,87808,10756480,-23126432,18823840,-6588344,823543]
dd=PP(D)
def trim(f):
 while f and not f[-1]:f.pop()
 return f
def pp(x):return [PP([Q(t)for t in a])for a in x]
def rem(f,g):
 assert g;f=f[:];a,b,_=g[-1].xgcd(dd);assert a.is_one()
 quo=[PP()for _ in range(max(0,len(f)-len(g)+1))]
 while len(f)>=len(g):
  d=len(f)-len(g);c=(f[-1]*b)%dd;quo[d]=c
  for i,h in enumerate(g):f[i+d]-=(h*c)%dd
  trim(f)
 return quo,f
def mon(f):
 a,b,_=f[-1].xgcd(dd);assert a.is_one()
 return [(h*b)%dd for h in f]
def mult(f,g):
 h=[PP()for _ in range(len(f)+len(g)-1)]
 for i,a in enumerate(f):
  for j,b in enumerate(g):h[i+j]+=(a*b)%dd
 return trim(h)
def count(v,debug=False):
 g=[PP([1])];used={}
 for key,M in v.items():
  for i,line in enumerate(M):
   for j,(n,d) in enumerate(line):
    tag=tuple(map(tuple,d))
    if tag in used:continue
    a=pp(d);assert a[-1].is_one();used[tag]=len(a)-1
    f,h=rem(g,a)
    if not h:continue
    b=a
    while h:
     h=mon(h);_,z=rem(b,h);b,h=h,z
    f,r=rem(a,b);assert not r;g=mult(g,f)
    if debug:print(key,i,j,'lcm degree',len(g)-1,flush=True)
 assert all(not rem(g,pp(d))[1]for d in used)
 return g
