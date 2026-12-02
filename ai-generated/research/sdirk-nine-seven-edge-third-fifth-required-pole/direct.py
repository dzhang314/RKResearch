"""Independent generic finite-place construction of both original gauges. No rational function from the determinant or transpose archives is used."""
from math import factorial,comb
from functools import lru_cache
from pathlib import Path
from fractions import Fraction
from flint import nmod_poly as Poly
import sys,json
from bridge import o,qclass,A
matrices=o.matrices
dat=json.loads((A.parent/'sdirk-nine-seven-edge-third-regular-one-parameter/parameter.json').read_text())
def mods(p,q,tag):
 def r(x):f=Fraction(x);return f.numerator*pow(f.denominator,-1,p)%p
 return [sum(r(x)*pow(q,j,p)for j,x in enumerate(c))%p for c in dat[tag]]
class RF:
 p=0
 def __init__(self,a,b=None):
  if isinstance(a,RF):
   self.a=a.a;self.b=a.b;return
  p=self.p
  if not isinstance(a,Poly):a=Poly([a],p)
  if b is None:b=Poly([1],p)
  if b.is_zero():raise ZeroDivisionError
  g=a.gcd(b);a,b=a//g,b//g;iv=pow(int(b.leading_coefficient()),-1,p);self.a=a*iv;self.b=b*iv
 def __add__(self,b):
  b=RF(b);return RF(self.a*b.b+self.b*b.a,self.b*b.b)
 __radd__=__add__
 def __neg__(self):return RF(-self.a,self.b)
 def __sub__(self,b):return self+-RF(b)
 def __rsub__(self,b):return RF(b)+(-self)
 def __mul__(self,b):
  b=RF(b);return RF(self.a*b.a,self.b*b.b)
 __rmul__=__mul__
 def __truediv__(self,b):
  b=RF(b);return RF(self.a*b.b,self.b*b.a)
 def __rtruediv__(self,b):return RF(b)/self
 def __pow__(self,n):return RF(self.a**n,self.b**n)
 def __repr__(self):return '('+str(self.a)+')/('+str(self.b)+')'
 def __bool__(self):return not self.a.is_zero()
 def __eq__(self,b):return not bool(self-RF(b))

def init(p,q,scale=False):
 C=lambda x:Poly(x,p);R=RF;w=R(C([0,1]));P=R(C(mods(p,q,'product_num')),C(mods(p,q,'product_den')));s=6-w;D=1+w*P/4;B=16*D/((s-2)*P+24*s-4*s*s-16);c=R(3*q);T=(7*q+2)%p
 @lru_cache(None)
 def mu(n,i):return R(sum(comb(n,j)*comb(i,k)*(-1)**(n-j+i-k)*factorial(k)*pow(factorial(j+k+1),-1,p)*pow(T,j+k,p)for j in range(n+1)for k in range(i+1))%p)
 m=[mu(4,j)for j in range(5)];r=[m[i+2]-2*m[i+1]-m[i]for i in range(3)];J=r[2]-s*r[1]+P*r[0];xi=c*c-2*c+B-1;psi=c*c-s*c+P;L=6*B*mu(7,0)*psi-((4+B)*c-4*B)*J;E=1+2*c-c*c-4*c*xi*J/L
 t=B if scale else R(1);return [(R(0),1/t),(R(2),B-1,B/t,R(0)),(s,P,D/t,R(0)),(c,E/t)],mu
def calc(p,q,scale):
 RF.p=p;R=RF;pa,mu=init(p,q,scale)
 three=[(i,0)for i in range(4)]+[(0,1),(1,1)];four=[(i,0)for i in range(5)]+[(i,1)for i in range(3)]+[(0,2)]
 rows,gauss=matrices(R,mu,pa,three,3);M=rows[:4];aa=gauss([v[:4]for v in M],[[-v[4],-v[5]]for v in M]);aa=aa+[[R(1),R(0)],[R(0),R(1)]]
 a,b=list(zip(*aa));g=lambda t:t[0]*t[5]-t[1]*t[4]+t[2]*t[3]
 gl,gc=g(a),g(b);gm=g([u+v for u,v in aa])-gl-gc;sg,pg=-gm/gl,gc/gl
 T=qclass((sg,pg),R);ps=[T(v,u)for u,v in aa];sx,px,eta,theta=ps[1]/ps[0],ps[3]/ps[0],ps[2]/ps[0],-ps[4]/ps[0];
 pairs=[tuple(T(x)for x in r)for r in pa]+[(sx,px,theta,eta)];r5,_=matrices(T,lambda n,i:T(mu(n,i)),pairs,four,2)
 normrows=[]
 for l,inds in enumerate(((0,1,2,3,4,8),(0,1,2,3,5,8),(0,1,2,3,4,9),(0,1,2,4,5,8),(0,1,3,4,5,8))):
  D=[[r5[i][j]for j in range(6)] for i in inds];out=T(1)
  # Original exact determinant certifier will use only the compact resulting functions, no modular Gaussian pivot handed forward.
  for j in range(6):
   k=next(k for k in range(j,6)if D[k][j])
   if k!=j:D[k],D[j]=D[j],D[k];out=-out
   pi=D[j][j];out=out*pi;iv=pi.inv()
   for k in range(j+1,6):
    z=D[k][j]*iv;D[k]=[a-z*b for a,b in zip(D[k],D[j])]
  normrows.append([out,out.norm()])
 return [h for t,h in normrows],pa[1][2]

def run(p,q,printed=True):
 un,B=calc(p,q,False);sc,_=calc(p,q,True);assert all(a==b*B**10 for a,b in zip(un,sc))
 nn=B.a*pow(int(B.a.leading_coefficient()),-1,p);dd=B.b*pow(int(B.b.leading_coefficient()),-1,p)
 def common(v):
  h=v[0]
  for y in v[1:]:h=h.gcd(y)
  return h
 a=common([r.a for r in un]);b=common([r.a for r in sc]);assert a==nn**8 and b==dd**10 and a.gcd(b).is_one()
 f=[]
 for z in un:
  d,r=divmod(z.a,nn**8);assert not r;f.append(d)
 assert common(f).is_one()
 if printed:print('independent Fp(w) pivots in both feature gauges',p,q,'five norm ratios B^10; numerator gcd degrees',a.degree(),b.degree(),'primitive cross-gcd 1; divided degrees',[x.degree()for x in f])
 return f
if __name__=='__main__':run(65537,3669);run(786433,744278)
