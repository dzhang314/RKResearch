"""Verify recovered coefficient candidates by identities of rational functions, with original Q(q)[w] polynomial arithmetic only."""
from flint import fmpq_mpoly_ctx as MC,fmpq as Q
from matrix import matrices
from guard import D as d0,count
from math import comb,factorial
from pathlib import Path
from functools import lru_cache
import sys,json,gzip
from fractions import Fraction
C=MC.get(('q','w'),ordering='lex');q0,w0=C.gens();D8=sum((x*q0**j for j,x in enumerate(d0)),C.constant(0));zero=C.constant(0);one=C.constant(1)
def red(y):return y%D8
atoms=[];names={};pows={}
def label(P):
 k=tuple(P.to_dict().items())
 if k not in names:names[k]=len(atoms);atoms.append(P)
 return names[k]
def prod(p,ls):
 for j,n in ls.items():
  if not n:continue
  k=(j,n)
  if k not in pows:pows[k]=red(atoms[j]**n)
  p=red(p*pows[k])
 return p
class H:
 __slots__=('n','f')
 def __init__(self,n=0,f=None):
  if isinstance(n,H):self.n,self.f=n.n,n.f;return
  if isinstance(n,(int,Q)):n=C.constant(n)
  self.n=red(n);self.f={}if not self.n or f is None else f
 def __bool__(self):return bool(self.n)
 def __neg__(self):return H(-self.n,self.f)
 def __add__(self,y):
  y=H(y)
  if not y:return self
  if not self:return y
  f={j:max(self.f.get(j,0),y.f.get(j,0))for j in self.f.keys()|y.f.keys()}
  return H(prod(self.n,{j:n-self.f.get(j,0)for j,n in f.items()})+prod(y.n,{j:n-y.f.get(j,0)for j,n in f.items()}),f)
 __radd__=__add__
 def __sub__(self,y):return self+-H(y)
 def __rsub__(self,y):return H(y)+(-self)
 def __mul__(self,y):
  y=H(y)
  if not self or not y:return H(0)
  f=self.f.copy()
  for i,n in y.f.items():f[i]=f.get(i,0)+n
  return H(red(self.n*y.n),f)
 __rmul__=__mul__
 def __truediv__(self,y):
  y=H(y);assert y
  if y.n.is_constant():return self*H(prod(one,y.f)/y.n)
  a=H(prod(one,y.f),{label(y.n):1});return self*a
 def __rtruediv__(self,y):return H(y)/self
 def __pow__(self,n):
  if not n:return H(1)
  return H(red(self.n**n),{j:n*v for j,v in self.f.items()})
 def __eq__(self,y):return not bool(self-H(y))
 def size(self):return (self.n.degrees(),sum(self.f.values()))
def rat(x):
 u,v=x
 def poly(a):
  return C.from_dict({(k,i):Q(y)for i,p in enumerate(a)for k,y in enumerate(p)if Q(y)})
 return H(poly(u))/H(poly(v))
def initial(scale=0):
 dat=json.loads((Path(__file__).resolve().parents[2]/'research/sdirk-nine-seven-edge-third-regular-one-parameter/parameter.json').read_text())
 w=H(w0);q=H(q0);P=rat([dat['product_num'],dat['product_den']])
 # Use a paid primitive denominator basis instead of introducing nested expressions as new denominator atoms.
 den=prod(one,P.f);pn=P.n;u=red(16*den+4*w0*pn);v=red((4-w0)*pn-4*(w0*w0-6*w0+4)*den);B=H(u)/H(v);D=H(u)/(16*H(den));s=6-w;c=3*q;T=7*q+2
 @lru_cache(None)
 def mu(n,i):return sum((Q(factorial(k),factorial(j+k+1))*comb(n,j)*comb(i,k)*(-1)**(n-j+i-k)*T**(j+k)for j in range(n+1)for k in range(i+1)),H(0))
 m=[mu(4,j).n for j in range(5)];rm=[m[i+2]-2*m[i+1]-m[i]for i in range(3)];cc=c.n;la=mu(7,0).n;pc=red(1+2*cc-cc*cc)
 psi=red((cc*cc-(6-w0)*cc)*den+pn);M=red((rm[2]-(6-w0)*rm[1])*den+rm[0]*pn);k=red((cc-4)*u+4*cc*v);L=red(6*u*la*psi-k*M);N=red(u*(6*pc*la*psi+red(cc**3-6*cc*cc+3*cc+4)*M));E=H(N)/H(L)
 t=B if scale else H(1);return [(H(0),1/t),(H(2),B-1,B/t,H(0)),(s,P,D/t,H(0)),(c,E/t)],mu
def verify(nfile):
 v=json.loads(gzip.decompress(Path(nfile).read_bytes()));pa,mu=initial()
 def load(key,F=H):
  def zz(x):return rat(x) if F is H else F(rat(x[0]),rat(x[1]))
  return [[zz(s)for s in row]for row in v[key]]
 def test(A,B,X):
  for i,row in enumerate(A):
   for k,col in enumerate(zip(*X)):
    value=sum((u*t for u,t in zip(row,col)),col[0]*0)-B[i][k];assert not value,('failed matrix identity',i,k)
 three=[(i,0)for i in range(4)]+[(0,1),(1,1)]
 T3=load('t3');raw,_=matrices(H,mu,pa,three,3,hk=test,known=T3);print('original Q(q,w) six-site transpose: 24 entries verified')
 pinv=load('pinv');test([r[:4]for r in raw[:4]],[[H(int(i==j))for j in range(4)]for i in range(4)],pinv);pencil=load('pencil');test([r[:4]for r in raw[:4]],[[-r[4],-r[5]]for r in raw[:4]],pencil);pp=pencil+[[H(1),H(0)],[H(0),H(1)]]
 # Verify all six original homogeneous source equations rather than relying on a generic symmetry argument.
 test(raw,[[H(0),H(0)]for r in raw],pp)
 a,b=list(zip(*pp));f=lambda t:t[0]*t[5]-t[1]*t[4]+t[2]*t[3];gl,gc=f(a),f(b);gm=f([u+v for u,v in pp])-gl-gc
 sg,pg=load('mod')[0];assert gl*load('lead_inv')[0][0]==1 and sg*gl+gm==0 and pg*gl-gc==0;print('original selected 4x4 inverse, all six wedge rows on both pencil columns, leading reciprocal and two Klein coefficients: verified')

 # Exact degree/count of the public rational witnesses, not a numerical or modular degree inference.
 seen=set();nb=0;nm=de=0
 for key,M in v.items():
  sizes=[];lc=0
  for row in M:
   for n,d in row:
    nb+=1;seen.add(tuple(map(tuple,d)));sizes.append((len(n)-1,len(d)-1))
    for pol in (n,d):
     for a in pol:
      assert len(a)<=8
      for h in map(Fraction,a):
       nm=max(nm,abs(h.numerator).bit_length());de=max(de,h.denominator.bit_length());lc+=1
  print(key,'fractions',len(sizes),'largest w numerator/denominator degrees',max(x for x,y in sizes),max(y for x,y in sizes),'rational coefficient slots',lc)
 print('individual K(w) fractions',nb,'distinct monic w denominators',len(seen),'sum degrees',sum(len(h)-1 for h in seen),'maximum rational numerator/denominator bits',nm,de)
 assert (nb,len(seen),nm,de)==(51,12,456,430)
 G=count(v);assert len(G)==37
 print('original K[w] monic common denominator of all 51 fractions: degree',len(G)-1)
 return G
if __name__=='__main__':verify(Path(__file__).with_name('pencil.json.gz'))
