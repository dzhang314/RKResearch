#!/usr/bin/env python3
"""Search or replay integral regular origin-chart fibres; finite pilot only."""
from fractions import Fraction
from pathlib import Path
import sys,json,itertools,random,argparse,math
ap=argparse.ArgumentParser();ap.add_argument('--research',type=Path,default=Path(__file__).resolve().parent.parent)
ap.add_argument('--find',action='store_true');ap.add_argument('--seeds',type=Path,default=Path(__file__).with_name('seeds.json'))
ap.add_argument('--exponent',type=int,default=2);ap.add_argument('--max',type=int,default=199);ap.add_argument('--out',type=Path)
arg=ap.parse_args();assert arg.exponent>=1;research=arg.research
sys.path.insert(0,str(research/'erk10-fifteen-split-fixed-q-spectrum'))
import spectrum as sp,literal as lit
class Z:
 __slots__=('v',)
 def __init__(self,z=0,b=1):
  if isinstance(z,Z):z=z.v
  if isinstance(b,Z):b=b.v
  if isinstance(z,Fraction):z,b=z.numerator,b*z.denominator
  self.v=(z*pow(b,-1,M))%M
 def __int__(self):return self.v
 def __bool__(self):return bool(self.v)
 def __eq__(self,b):return self.v==Z(b).v
 def __hash__(self):return hash(self.v)
 def __add__(self,b):return Z(self.v+Z(b).v)
 __radd__=__add__
 def __sub__(self,b):return Z(self.v-Z(b).v)
 def __rsub__(self,b):return Z(Z(b).v-self.v)
 def __mul__(self,b):return Z(self.v*Z(b).v)
 __rmul__=__mul__
 def __truediv__(self,b):return Z(self.v,b)
 def __rtruediv__(self,b):return Z(b,self.v)
 def __pow__(self,n):return Z(pow(self.v,n,M))
 def __neg__(self):return Z(-self.v)
 def __repr__(self):return str(self.v)
sp.F=lit.F=Z
def unit(x):return bool(int(x)%p)
def units(*xs):
 if not all(unit(x)for x in xs):raise ValueError('nonunit guard')
def lin(mat,rhs,k):
 rows=[list(row)+[b] for row,b in zip(mat,rhs)]
 for j in range(k):
  pv=next((i for i in range(j,len(rows))if unit(rows[i][j])),None)
  if pv is None:raise ValueError('rank')
  rows[j],rows[pv]=rows[pv],rows[j];v=rows[j][j];rows[j]=[x/v for x in rows[j]]
  for i in range(len(rows)):
   if i!=j:
    v=rows[i][j];rows[i]=[x-v*y for x,y in zip(rows[i],rows[j])]
 assert all(row[-1]==0 for row in rows[k:])
 return [r[-1]for r in rows[:k]]
lit.lin=lin
nod=lambda *x:sp.nodes(x)
mul=sp.mul;mom=sp.moment;ev=sp.val
def det(a,b,c):
 return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
def outer(c,f):
 om=210*c**3-336*c*c+168*c-28;m=nod(Z(0),Z(0),c,c);jm=sp.primitive(m)
 H=mul(nod(Z(0),c),[c*(c-1),c*(om-1)+2])
 ls=[[mom(mul(nod(Z(1)),v),j) for j in range(4)]for v in (jm,mul(nod(f),m),mul(nod(f),H))]
 u=[(-1)**j*det(*[x[:j]+x[j+1:]for x in ls])for j in range(4)];units(u[-1])
 return [x/u[-1]for x in u]
def hpoly(c,d,f,r,g,h):
 ims=sp.late(c,d,g,r);e,ff,hh,m,jm=ims
 if (ff,hh)!=(f,h):raise ValueError('late consistency')
 T=nod(f,g,h);B=nod(Z(0),Z(1),c);de=nod(d,e);E=mul(mul(B,T),de);e0,e1=mom(E),mom(E,1)
 J=d*e*mom(mul(mul(B,T),nod(r,c)))
 V=sp.cubic(c);phi=mul(mul(nod(Z(1),c),de),sp.add(V,sp.scale(T,-V[0]/T[0])))
 l0,l1,l2=(mom(phi,j) for j in range(3))
 x=e0*r*c*c-2*J*c;y=e0*(-r*c-c*c)+e1*c+(c+2)*J;z=-e1*r*c*c+J*c*c
 D=x*l0+y*l1;units(D);s=(y*l2-z*l0)/D;b=(-z*l1-x*l2)/D
 return [b,-s,Z(1)],ims
def tableau(c,d,f,r,g,h,a,b,ims):
 e=ims[0]
 labels=[Z(0),Z(1),a,b,c,d,e,f,g,h,r]
 if len({int(z)%p for z in labels})!=11:raise ValueError('collision')
 st=sp.head(c,d,g,r,a,b,ims,origin=True)
 units(*(st['w'][z] for z in [a,b,d,e,f,g,h]),st['Lc'],st['u'][r])
 z=sp.nonlinear(st);units(sp.val(z['quad'],c),z['w'][3],z['w'][4])
 av=1-h;host=1-r;t=lit.fixed_t(host,av,z['eta'][9]);units(sp.val(nod(Z(0),host,t),av))
 A,bv,cv=lit.full(st,z,Z(1,8));bush=11*sum(w*y**10 for w,y in zip(bv,cv))-1;units(bush)
 return dict(modulus=M,A=[[int(v)for v in row] for row in A],b=list(map(int,bv)),c=list(map(int,cv)),bush_defect=int(bush))
def lift(cs,u):
 z=Z(u);der=[k*v for k,v in enumerate(cs)if k];units(ev(der,z))
 for i in range((arg.exponent-1).bit_length()):z=z-ev(cs,z)/ev(der,z)
 assert ev(cs,z)==0
 return z
def prime(p):return p>1 and all(p%d for d in range(2,math.isqrt(p)+1))
def verify_seed(k):
 global M
 q,c,d,f,r,g,h,a,b=k;assert q==p
 M=p**arg.exponent;c,d,f=map(Z,(c,d,f));U=outer(c,f);r,g,h=[lift(U,z)for z in (r,g,h)]
 hp,ims=hpoly(c,d,f,r,g,h);a,b=[lift(hp,z)for z in (a,b)]
 return tableau(c,d,f,r,g,h,a,b,ims)
def find_seed():
 global M
 M=p;sqrt={x*x%p:x for x in range(1,p)};rng=random.Random(732928+p)
 # First the single published line, then a bounded deterministic 3-parameter portfolio.
 cs=[] if p==13 else [('line',(-2+Z(10,3)*i,-Z(1+i,2),-Z(1,9)+Z(94,117)*i)) for i in range(p)]
 if p==11:cs.extend(('box',q)for q in itertools.product(range(2,p),repeat=3))
 else:cs.extend(('box',(rng.randrange(2,p),rng.randrange(2,p),rng.randrange(2,p)))for _ in range(3000))
 for j,(where,tup) in enumerate(cs):
  c,d,f=map(Z,tup)
  if len({0,1,int(c),int(d),int(f)})!=5:continue
  try:U=outer(c,f)
  except (ValueError,ZeroDivisionError):continue
  u0,u1,u2,_=map(int,U);roots=[z for z in range(p)if ((z+u2)*z*z+u1*z+u0)%p==0]
  if len(roots)!=3:continue
  for r,g,h in itertools.permutations(map(Z,roots)):
   try:
    hp,ims=hpoly(c,d,f,r,g,h);disc=int(hp[1]**2-4*hp[0]);q=Z(sqrt[disc])
    for a,b in [((-hp[1]+q)/2,(-hp[1]-q)/2),((-hp[1]-q)/2,(-hp[1]+q)/2)]:
     try:
      literal=tableau(c,d,f,r,g,h,a,b,ims)
      return [p]+list(map(int,(c,d,f,r,g,h,a,b))),where,j+1,literal['bush_defect']
     except (sp.Reject,ZeroDivisionError,ValueError):continue
   except (sp.Reject,KeyError,ValueError,ZeroDivisionError):continue
 return None
if arg.find:
 seeds={}
 for p in [q for q in range(11,arg.max+1)if prime(q) and q!=13]:
  s=find_seed()
  if s:seeds[str(p)]=s[0];print('found',p,s[1:],flush=True)
  else:print('no regular survivor in bounded portfolio',p,flush=True)
 arg.seeds.write_text(json.dumps(seeds,indent=1)+'\n')
else:seeds=json.loads(arg.seeds.read_text())
if arg.out:arg.out.mkdir(parents=True,exist_ok=True)
for s in seeds.values():
 p=s[0];d=verify_seed(s)
 if arg.out:(arg.out/(f'tableau-{p}sq.json' if arg.exponent==2 else f'tableau-{p}pow{arg.exponent}.json')).write_text(json.dumps(d,separators=(',',':'))+'\n')
 print('simple-root regular lift',p,'modulus',d['modulus'],'normalized bush defect',d['bush_defect'],flush=True)
