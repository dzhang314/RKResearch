"""Exploratory p-adic exact-recovery backend. Every finally accepted symbolic object will require original K[w] verification."""
from flint import fmpz_mod_poly_ctx as PC,nmod_poly as NP
from matrix import matrices
from guard import D as d0
from fractions import Fraction
from functools import lru_cache
from math import comb,factorial
import time,sys,os,json,gzip
from pathlib import Path
data=json.loads((Path(__file__).resolve().parents[1]/'sdirk-nine-seven-edge-third-regular-one-parameter/parameter.json').read_text())
def mods(p,q,tag):
 def co(x):
  f=Fraction(x);return f.numerator*pow(f.denominator,-1,p)%p
 return [sum(co(j)*pow(q,i,p)for i,j in enumerate(a))%p for a in data[tag]]
def liftq(q,p,n):
 mod=p**n
 eval0=lambda a,x:sum(a0*pow(x,i,mod)for i,a0 in enumerate(a))%mod;dd=[i*d0[i]for i in range(1,len(d0))]
 for k in range(n.bit_length()):q=(q-eval0(d0,q)*pow(eval0(dd,q),-1,mod))%mod
 assert not eval0(d0,q);return q
class R:
 __slots__=('a','b')
 C=None;mod=0;p=0
 def __init__(self,a,b=None):
  if isinstance(a,R):self.a,self.b=a.a,a.b;return
  C=R.C
  if isinstance(a,int):a=C([a])
  if b is None:b=C(1)
  if not b:raise ZeroDivisionError
  if not a:self.a,self.b=C(0),C(1);return
  if b.degree()>0 and a.degree()>0:
   # Every Euclidean pivot of a finite-precision image must be a unit; composite-ring generic gcd is not assumed.
   if self.mod==self.p:x=a.gcd(b)
   elif os.environ.get('SLOW_GCD'):
    x,y=a,b
    while y:
     assert int(y.leading_coefficient())%self.p
     x,y=y,x%y
   else:
    x,_,_=a.xgcd(b)
    assert int(x.leading_coefficient())%self.p
   if x.degree()>0:a,b=a//x,b//x
  ib=pow(int(b.leading_coefficient()),-1,self.mod);self.a,self.b=a*ib,b*ib
 def __add__(self,y):y=R(y);return R(self.a*y.b+self.b*y.a,self.b*y.b)
 __radd__=__add__
 def __neg__(self):z=object.__new__(R);z.a,z.b=-self.a,self.b;return z
 def __sub__(self,y):return self+-R(y)
 def __rsub__(self,y):return R(y)+(-self)
 def __mul__(self,y):y=R(y);return R(self.a*y.a,self.b*y.b)
 __rmul__=__mul__
 def __truediv__(self,y):y=R(y);return R(self.a*y.b,self.b*y.a)
 def __rtruediv__(self,y):return R(y)/self
 def __pow__(self,n):return R(self.a**n,self.b**n)if n else R(1)
 def __bool__(self):return bool(self.a)
 def __eq__(self,y):y=R(y);return self.a==y.a and self.b==y.b
def init(p,q,scale=False):
 C=R.C;w=R(C([0,1]));P=R(C(mods(p,q,'product_num')),C(mods(p,q,'product_den')));s=6-w;D=1+w*P/4;B=16*D/((s-2)*P+24*s-4*s*s-16);c=R(3*q);T=(7*q+2)%p
 @lru_cache(None)
 def mu(n,i):return R(sum(comb(n,j)*comb(i,k)*(-1)**(n-j+i-k)*factorial(k)*pow(factorial(j+k+1),-1,p)*pow(T,j+k,p)for j in range(n+1)for k in range(i+1))%p)
 m=[mu(4,j)for j in range(5)];r=[m[i+2]-2*m[i+1]-m[i]for i in range(3)];J=r[2]-s*r[1]+P*r[0];xi=c*c-2*c+B-1;psi=c*c-s*c+P;L=6*B*mu(7,0)*psi-((4+B)*c-4*B)*J;E=1+2*c-c*c-4*c*xi*J/L
 t=B if scale else R(1);return [(R(0),1/t),(R(2),B-1,B/t,R(0)),(s,P,D/t,R(0)),(c,E/t)],mu
def run(p,q,n,phase=4,scale=False):
 st=time.perf_counter();Q=liftq(q,p,n);mod=p**n;R.mod=mod;R.p=p;R.C=(lambda obj: NP([obj]if isinstance(obj,int)else obj,p))if n==1 else PC(mod);pa,mu=init(mod,Q,scale);records={}
 def encode(z):return [[int(v)for v in y]for y in(z.a,z.b)]if isinstance(z,R)else [encode(z.a),encode(z.b)]
 def record(key,mat):records[key]=[[encode(z)for z in row]for row in mat]
 def hook(key):return lambda M,B,T:record(key,T)
 three=[(i,0)for i in range(4)]+[(0,1),(1,1)];four=[(i,0)for i in range(5)]+[(i,1)for i in range(3)]+[(0,2)]
 rows,gauss=matrices(R,mu,pa,three,3,hk=hook('t3'));M=rows[:4];aa=gauss([v[:4]for v in M],[[-v[4],-v[5]]for v in M]);record('pencil',aa);record('pinv',gauss([v[:4]for v in M],[[R(int(i==j))for j in range(4)]for i in range(4)]));aa=aa+[[R(1),R(0)],[R(0),R(1)]]
 a,b=list(zip(*aa));g=lambda t:t[0]*t[5]-t[1]*t[4]+t[2]*t[3]
 gl,gc=g(a),g(b);gm=g([u+v for u,v in aa])-gl-gc;sg,pg=-gm/gl,gc/gl;record('mod',[[sg,pg]]);record('lead_inv',[[1/gl]])
 return records
