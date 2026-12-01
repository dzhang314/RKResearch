#!/usr/bin/env python3
"""Exact moving-quartic norm guards; stdlib interpolation and optional direct FLINT."""
from hashlib import sha256
from math import isqrt, prod
from os import environ,pathsep
from pathlib import Path
from runpy import run_path
try:
    if environ.get("RK_DIRK14_STDLIB_ONLY"): raise ImportError
    from flint import fmpz_mod_poly_ctx
except ImportError:
    fmpz_mod_poly_ctx=None
if environ.get("RK_DIRK14_REQUIRE_FLINT"): assert fmpz_mod_poly_ctx is not None

HERE=Path(__file__).resolve().parent
tag="dirk14-m6-corefree-fixed-quintic-seven-head-chronology"
digest=dict(row.split("\t") for row in (HERE/"PINNED.tsv").read_text().splitlines()[1:])[tag]
roots=tuple(Path(x).resolve() for x in environ.get("RK_M5_INPUT_ROOTS",str(HERE.parent)).split(pathsep))
root=next(r/tag for r in roots if (r/tag/"SHA256SUMS").is_file()
          and sha256((r/tag/"SHA256SUMS").read_bytes()).hexdigest()==digest)
pins={f.removeprefix("*"):h for h,f in
      (row.split(maxsplit=1) for row in (root/"SHA256SUMS").read_text().splitlines())}
source=root/"replay.py"
assert sha256(source.read_bytes()).hexdigest()==pins["replay.py"]
lib=run_path(str(source))

class FF:
 def __init__(self,p): self.p=p;self.dim=1
 def i(self,x):return x%self.p
 def a(self,x,y):return (x+y)%self.p
 def b(self,x):return -x%self.p
 def m(self,x,y):return x*y%self.p
 def flat(self,x):return [x]
 def basis(self):return [1]
class Ext:
 def __init__(self,A,f):
  self.parent=A; self.f=f;self.n=len(f)-1;self.dim=self.n*A.dim
  assert f[-1]==A.i(1)
 def lift(self,x):return (x,)+(self.parent.i(0),)*(self.n-1)
 def i(self,x):return self.lift(self.parent.i(x))
 def a(self,x,y):return tuple(self.parent.a(a,b) for a,b in zip(x,y))
 def b(self,x):return tuple(self.parent.b(a) for a in x)
 def m(self,x,y):
  A=self.parent;n=self.n; a=A.a;b=A.b;m=A.m
  ans=[A.i(0) for _ in range(2*n-1)]
  for j,u in enumerate(x):
   for k,v in enumerate(y):
    ans[j+k]=a(ans[j+k],m(u,v))
  for k in range(2*n-2,n-1,-1):
   for j,c in enumerate(self.f[:-1]):
    ans[k-n+j]=a(ans[k-n+j],b(m(ans[k],c)))
  return tuple(ans[:n])
 def var(self):return (self.parent.i(0),self.parent.i(1))+(self.parent.i(0),)*(self.n-2)
 def flat(self,x):return [y for z in x for y in self.parent.flat(z)]
 def basis(self):
  A=self.parent
  return [tuple(b if j==i else A.i(0) for j in range(self.n)) for i in range(self.n) for b in A.basis()]
class E:
 def __init__(self,A,v):self.A=A;self.v=v
 def __add__(self,a):
  if isinstance(a,int):a=E(self.A,self.A.i(a))
  assert self.A is a.A
  return E(self.A,self.A.a(self.v,a.v))
 __radd__=__add__
 def __neg__(self):return E(self.A,self.A.b(self.v))
 def __sub__(self,a):return self+-a
 def __rsub__(self,a):return a+-self
 def __mul__(self,a):
  if isinstance(a,int):a=E(self.A,self.A.i(a))
  assert self.A is a.A
  return E(self.A,self.A.m(self.v,a.v))
 __rmul__=__mul__
 def __pow__(self,k):
  r=E(self.A,self.A.i(1))
  for _ in range(k):r=r*self
  return r
 def lift(self,A):
  assert self.A is A.parent
  return E(A,A.lift(self.v))
 def cols(self):return [self.A.flat(self.A.m(self.v,z)) for z in self.A.basis()]
def ev(f,t):
 r=0
 for c in reversed(f):r=r*t+c
 return r
def quotient(f,t):
 r=[f[-1]]
 for a in f[-2:0:-1]:r.append(a+t*r[-1])
 return list(reversed(r))
class PF:
 def __init__(self,p): self.ctx=fmpz_mod_poly_ctx(p);self.dim=1
 def i(self,x): return self.ctx(x)
 def a(self,x,y):return x+y
 def b(self,x):return -x
 def m(self,x,y):return x*y
 def flat(self,x):return [x]
 def basis(self):return [self.i(1)]

def EE(A,z): return E(A,A.lift(z)) if isinstance(z,tuple) else E(A,A.i(z))

def det_poly(cols,fctx):
 n=len(cols)
 M=[[cols[j][i] for j in range(n)] for i in range(n)]
 s,last=fctx(1),fctx(1)
 for k in range(n-1):
  i=next((i for i in range(k,n) if not M[i][k].is_zero()),None)
  if i is None:return fctx(0)
  if i!=k:M[k],M[i]=M[i],M[k];s=-s
  d=M[k][k]
  for i in range(k+1,n):
   for j in range(k+1,n):
    M[i][j],r=divmod(d*M[i][j]-M[i][k]*M[k][j],last)
    assert r.is_zero()
   M[i][k]=fctx(0)
  last=d
 return s*M[-1][-1]

def eval_to(reprcoeff,alg,x):
 return ev([E(alg,co) for co in reprcoeff],x)

def to_ext(k,*algs):
 for A in algs:k=A.lift(k)
 return k

def getbase(p,a,R):
 A=lib['Arithmetic'](p)
 P=A.hull(r for r in R if r!=a)
 v=[r for r in R if r!=a]
 T=[A.J(A.mul([0,1],P),r) for r in v]
 F=lib['models'](A,R,a)[1]
 W=[A.div(t,A.ev(F,r)) for t,r in zip(T,v)]
 H=A.interp(v,W)
 C=A.rem(A.mul([0,1],H),P)
 assert len(H)==len(C)==5 or len(H)==5 and len(C)<5
 C += [0]*(5-len(C))
 q=A.mul([0,1],A.interp(v,[A.div(w*(r-a),r) for r,w in zip(v,W)]))
 assert A.ev(q,a)
 assert A.ev(H,a) and H[4]
 rl=A.div(C[4],H[4])
 assert A.c(C[3]-rl*H[3])
 refl=A.div(A.ev(C,a),A.ev(H,a))
 # early ghost third with r=0: first two roots sum/ab from actual third law
 small=[A.div(3*a*a,10),A.div(-6*a,5),1]
 hrem=A.rem(H,small);crem=A.rem(C,small)
 assert A.rank([hrem,crem],2)==2
 return A,P,H,C,refl,(A.ev(q,a),A.ev(H,a),H[4],A.c(C[3]-rl*H[3]))

def pairtowers(f,A0):
 Ax=Ext(A0,f); x0=E(Ax,Ax.var())
 f1=quotient([E(Ax,Ax.lift(j)) for j in f],x0)
 Ay=Ext(Ax,[r.v for r in f1]);x,y=x0.lift(Ay),E(Ay,Ay.var())
 f2=quotient([z.lift(Ay) for z in f1],y)
 return Ax,Ay,x,y,f2

def fixed_Z(a,H,C,refl,base):
 M=base.add(C,base.scale(-refl,H))
 if len(M)<=4 or M[4]==0:return "leading drop"
 f=base.scale(base.div(1,M[4]),M)
 A0=FF(base.p)
 Ax,Ay,x,y,f2=pairtowers(f,A0)
 Az=Ext(Ay,[r.v for r in f2]);x,y=x.lift(Az),y.lift(Az);z=E(Az,Az.var())
 e3=z*(x*x+y*y-4*x*y)+x*y*(x+y)
 return base.rank(e3.cols(),24)
def norm_operands(A0,hc,L,r,P):
 f=[A0.m(h,L**(3-i)) for i,h in enumerate(hc[:4])]+[A0.i(1)]
 Ax,Ay,x,y,f2=pairtowers(f,A0)
 scaled=[A0.m(A0.i(k),L**(5-i)) for i,k in enumerate(P)]
 Px=eval_to([to_ext(t,Ax,Ay) for t in scaled],Ay,x)
 Py=eval_to([to_ext(t,Ax,Ay) for t in scaled],Ay,y)
 m=E(Ay,to_ext(A0.m(L,r),Ax,Ay))
 Ux=x**3*(2*y-x); Uy=y**3*(2*x-y)
 E0=Px*(y-m)*Uy-Py*(x-m)*Ux
 D=x*x+y*y-4*x*y
 N=-x*y*(x+y)
 V=f2[0]*D**2+f2[1]*D*N+N**2
 return E0.cols(),V.cols()

def det_int(cols,p):
 n=len(cols)
 # A transposed multiplication matrix has the same determinant.
 mat=[c[:] for c in cols]
 out=1
 for i in range(n):
  j=next((j for j in range(i,n) if mat[j][i]%p),None)
  if j is None: return 0
  if i!=j:
   mat[i],mat[j]=mat[j],mat[i]
   out=-out
  d=mat[i][i]%p
  out=out*d%p
  inv=pow(d,-1,p)
  for j in range(i+1,n):
   s=mat[j][i]*inv%p
   if s:
    row=mat[j]; upper=mat[i]
    for k in range(i+1,n): row[k]=(row[k]-s*upper[k])%p
    row[i]=0
 return out%p

def equally_spaced(values,B):
 ans=[0]; ns=[1]
 diff=values[:]
 for i in range(len(values)):
  ans=B.add(ans,B.scale(diff[0],ns))
  if len(diff)>1:
   diff=[B.c(y-x) for x,y in zip(diff,diff[1:])]
   ns=B.scale(B.div(1,i+1),B.mul(ns,[-i,1]))
 return B.trim(ans)

def run(p,a,R):
 B,P,H,C,refl,guards=getbase(p,a,R)
 Q,P0,H0,C0,r0,guards0=getbase(None,a,R)
 assert (P,H,C)==tuple([lib['red'](c,p) for c in q] for q in (P0,H0,C0))
 assert [refl,*guards]==[lib['red'](v,p) for v in (r0,*guards0)]
 assert fixed_Z(a,H,C,refl,B)==24
 L=[C[4],B.c(-H[4])]
 # Check square-freeness of the moving quartic at one integral point.
 for n in range(8):
  sample=B.add(C,B.scale(-n,H))
  dd=[i*sample[i]%p for i in range(1,len(sample))]
  if sample[4] and len(B.gcd(sample,dd))==1: break
 else: raise AssertionError("no simple fixed specialization")
 rows=[[],[]]
 for r in range(133):
  hc=[B.c(x-r*y) for x,y in zip(C,H)]
  Lr=hc[4]
  e,v=norm_operands(FF(p),hc,Lr,r,P)
  rows[0].append(det_int(e,p))
  rows[1].append(det_int(v,p))
 n1=equally_spaced(rows[0],B)
 n2=equally_spaced(rows[1][:73],B)
 assert all(B.ev(n2,r)==rows[1][r] for r in range(73,133))
 assert len(n1)==133 and len(n2)==73
 gcd=B.gcd(n1,n2)
 assert gcd==[v%p for v in B.hull([B.div(-L[0],L[1])]*42)]
 if fmpz_mod_poly_ctx:
  A0=PF(p); c=A0.ctx; r=c.gen()
  hc=[c(x)-c(y)*r for x,y in zip(C,H)]
  E0,V=norm_operands(A0,hc,hc[4],r,P)
  f1,f2=det_poly(E0,c),det_poly(V,c)
  assert not f1.is_zero() and not f2.is_zero()
  assert c(n1)==f1 and c(n2)==f2 and c(gcd)==f1.gcd(f2)
 print(p,a,'fixed-rho',refl,'rank=24','guards',guards,
       'norm degrees',len(n1)-1,len(n2)-1,'gcd',len(gcd)-1,
       'leading',n1[-1],n2[-1],flush=True)
 return [*guards,n1[-1],n2[-1]]
if __name__=='__main__':
 import sys
 for p in map(int,sys.argv[1:] or lib['PLACES']):
  assert all(p%d for d in range(2,isqrt(p)+1))
  B=lib['Arithmetic'](p);R=tuple(r for r in range(p) if B.ev(lib['D'],r)==0)
  assert len(R)==6 and 0 not in R and 1 not in R
  assert B.scale(429,B.hull(R))==[x%p for x in lib['D']]
  checks=[run(p,a,R) for a in R]
  print(p,'products', [prod(col)%p for col in zip(*checks)],flush=True)
 print('Verified integer pointwise Gaussian/interpolation.' +
       (' Direct FLINT polynomial Bareiss agrees.' if fmpz_mod_poly_ctx else ' Standard library only.'))
