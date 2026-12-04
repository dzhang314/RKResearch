"""Spectral pencil of the original three exterior sites, over the fixed number field."""
import importlib.util
import sys
from functools import reduce
from math import prod
from pathlib import Path
from flint import nmod_mpoly_ctx

base=Path(__file__).resolve().parent.parent
prefix='erk12-nineteen-protected-four-four-neutral-complementary-'
sys.path.insert(0,str(base/(prefix+'paired-complete')))
from certificate import K,roots,monic,J,ev,orbits,sp,rem,T,M,ZERO,ONE,lead,DT,det,norm,P0,tout

source=base/(prefix+'one-accessory-literal-complete')/'check.py'
spec=importlib.util.spec_from_file_location('three_exterior_flags',source)
lib=importlib.util.module_from_spec(spec)
spec.loader.exec_module(lib)

def geometry(pi):
 a,*xs=[roots[k] for k in pi];s=[1-x for x in xs];b=xs[0];nd=[K(0),*roots,K(1)];f=monic(nd[:-1]);G=lambda u:J(f,u)
 def card(k):
  l=monic(z for z in nd if z!=k);return [u/ev(l,k) for u in l]
 def cardN(k):
  l=card(k);return [J(l,x)-G(x)*J(l,a)/G(a) for x in xs]
 def cardE(k):
  l=card(k);return [J(l,x)-G(x)*(J(l,a)*(x-b)/(G(a)*(a-b))+J(l,b)*(x-a)/(G(b)*(b-a))) for x in xs]
 return s,xs,a,[cardN(k) for k in xs],[cardE(k) for k in xs],[G(x) for x in xs],[J(card(k),K(1)) for k in xs]
def prep(pi):
 s,xx,a,N,E,gv,bt=geometry(pi)
 m=[[sp(N[j][i])-(T+M*sp(s[i]) if i==j else ZERO) for j in range(4)] for i in range(4)]
 D=det(m);D=rem(D*sp(1/lead(D)[1]));assert DT(D)[-1]==ONE
 d=[1/prod((si-sj for sj in s if sj!=si),start=K(1)) for si in s]
 def red(p):return rem(p%D)
 cfs=[]
 for row in range(4):
  u=[(-1)**i*det([r[:i]+r[i+1:] for j,r in enumerate(m) if j!=row]) for i in range(4)]
  v=[red(f*(T+M*sp(si))) for f,si in zip(u,s)]
  cfs.append((u,v))
 return s,xx,a,N,E,gv,bt,m,D,d,cfs
def bfirst(pre,q,rows):
 s,xx,a,N,E,gv,bt,m,D,d,cfs=pre
 rd=lambda f:rem(f%D);P=[i for i in range(4) if i!=q]
 fs=[];eq=[]
 for row in rows:
  u,v=cfs[row];out=ZERO
  for i in P:
   aa=rd(v[P[(P.index(i)+1)%3]]*v[P[(P.index(i)+2)%3]])
   mm=sum((rd(sp(E[j][i])*v[j]) for j in range(4)),ZERO)
   out+=rd(sp(d[i]*(s[i]-s[q]))*rd(aa*mm))
  eq.append(rd(out));fs.append(norm(D,rd(out)))
 g=reduce(P0.gcd,fs)
 assert [f.degree() for f in fs]==[26]*4 and g.degree()==17
 return g,eq
def residue(pre,g,p=479,w=44,debug=False):
 s,xx,a,N,E,gv,bt,m,D,d,cfs=pre
 def val(n):return sum(int(t.numer())*pow(int(t.denom()),-1,p)*pow(w,j,p) for j,t in enumerate(n.w))%p
 c=nmod_mpoly_ctx.get(('a','b'),p)
 def red(poly):
  ret={}
  for (i,j,k),t in poly.terms():ret[i,j]=(ret.get((i,j),0)+int(t.numer())*pow(int(t.denom()),-1,p)*pow(w,k,p))%p
  return c.from_dict(ret)
 di=red(D);gg=c.from_dict({(0,j):val(q) for j,q in enumerate(g.c)})
 assert gg.degrees()==(0,g.degree()) and gg.leading_coefficient()==1 and di.degrees()[0]==4 and di.leading_coefficient()==1
 rd=lambda f:(f%di)%gg
 R=[]
 for uu,v in cfs:
  h=[red(i) for i in uu]
  r=lib.common_result(h,N,s,d,lambda f,v:rd(f+v),lambda f,v:rd(f*v),K(1),lambda n:c.constant(val(n)))
  R.append(r)
 inn=[di.resultant(r,'a') for r in R]
 agg=reduce(lambda a,b:a.gcd(b),[gg,*inn])

 return c,di,gg,red,rd,R,agg
def common_anchor(pre):
 s,xx,a,N,E,gv,bt,m,D,d,cfs=pre
 rd=lambda f:rem(f%D)
 R=lib.common_result(cfs[0][0],N,s,d,lambda f,g:rd(f+g),lambda f,g:rd(f*g),K(1),sp)
 f=norm(D,R)
 assert f.degree()==96
 return f/f.c[-1]

class Field:
 def __init__(self,g): self.g=g;self.zero=P0(0);self.one=P0(1)
 def cut(self,a):return a.div(self.g)[1]
 def inv(self,a):
  a,b=self.g,a;p,q=P0(0),P0(1)
  while b:
   v,r=a.div(b);a,b=b,r;p,q=q,p-v*q
  assert a.degree()==0;return self.cut(p/a.c[0])
 def poly(self,f):
  return self.trim([self.cut(tout(t)) for t in DT(f)]) if f else []
 @staticmethod
 def trim(a):
  while a and not a[-1]:a.pop()
  return a
 def gcd(self,a,b):
  a=a.copy();b=b.copy()
  while b:
   z=self.inv(b[-1])
   while len(a)>=len(b):
    k=len(a)-len(b);c=self.cut(a[-1]*z)
    for i,v in enumerate(b):a[k+i]=self.cut(a[k+i]-c*v)
    self.trim(a)
   a,b=b,a
  if a:
   z=self.inv(a[-1]);a=[self.cut(v*z) for v in a]
  return a
 def ev(self,f,t):
  r=self.zero
  for v in self.poly(f)[::-1]:r=self.cut(r*t+v)
  return r
