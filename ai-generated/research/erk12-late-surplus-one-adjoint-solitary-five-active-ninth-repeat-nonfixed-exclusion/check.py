"""Universal exact numerator degree bounds; ordered-node good-resultant certificates."""
from pathlib import Path
from itertools import permutations
import contextlib
import io
import runpy
import sympy as s
from flint import fmpq_mpoly_ctx as Ctx,fmpq_mpoly as Poly,fmpq
X,Y,R=s.symbols('X Y R')
prev=Path(__file__).resolve().parent.parent/"erk12-late-surplus-one-adjoint-solitary-five-active-ninth-repeat-finite-active-clocks"/"check.py"
with contextlib.redirect_stdout(io.StringIO()):
 d=runpy.run_path(str(prev))
G,K,C1,C0=[d[n] for n in ("g","k","C1","C0")]
ctx=Ctx.get(('B','Y'));B,Yp=ctx.gens();ONE=ctx.constant(1);ZERO=ctx.constant(0)
class Rat:
 __slots__=('n','d')
 def __init__(self,n=0,d=1):
  if isinstance(n,Rat):assert d==1;self.n,self.d=n.n,n.d;return
  if not isinstance(n,Poly):n=ONE*n
  if not isinstance(d,Poly):d=ONE*d
  if d.is_zero():raise ZeroDivisionError
  h=n.gcd(d);nn,dd=n//h,d//h
  assert h*nn==n and h*dd==d
  n,d=nn,dd
  z=1/d.leading_coefficient();self.n=n*z;self.d=d*z
 def __add__(self,b):
  b=Rat(b);return Rat(self.n*b.d+b.n*self.d,self.d*b.d)
 __radd__=__add__
 def __neg__(self):return Rat(-self.n,self.d)
 def __sub__(self,b):return self+-Rat(b)
 def __rsub__(self,b):return Rat(b)+-self
 def __mul__(self,b):
  b=Rat(b);return Rat(self.n*b.n,self.d*b.d)
 __rmul__=__mul__
 def __truediv__(self,b):
  b=Rat(b);return Rat(self.n*b.d,self.d*b.n)
 def __rtruediv__(self,b):return Rat(b)/self
 def __pow__(self,n):return Rat(self.n**n,self.d**n) if n>=0 else Rat(self.d**(-n),self.n**(-n))
 def __repr__(self):return f'Rat({self.n.degrees()}/{self.d.degrees()})'
 def __bool__(self):return not self.n.is_zero()
def from_sym(f,symbols,ctx):
 return ctx.from_dict({m:fmpq(int(s.numer(c)),int(s.denom(c))) for m,c in s.Poly(f,*symbols).terms()})
def rat_sym(f):return Rat(*(from_sym(q,(X,Y),ctx) for q in s.cancel(f).as_numer_denom()))
b=Rat(B);y=Rat(Yp);gb=rat_sym(G);kb=rat_sym(K);x=y*(y-2)*(2*y-5)/(3*y*y-15*y+20);cc=6*y**4-60*y**3+225*y*y-360*y+200
vy=-y**3*(y*y-10*y+20)/(4*cc);uy=(y-2)*vy;gy=(y-x)*uy
U=y**3*(y-2)*(y-1)*(y*y-6*y+10)**2/(2*cc);J=lambda z:z**3*(3*z*z-15*z+20)/48;ky=J(y)-5*U/4
clocks=list(map(Rat,[1,2]))+[x,y,b];gs=[(1-x)/4,Rat(),Rat(),gy,gb];ks=[J(k) for k in clocks[:3]]+[ky,kb]
# Exact polynomial numerator coefficients with a common denominator; no arbitrary content removal.
def common(vec):
 H=ONE
 for f in vec:
  q=H*f.d;h=H.gcd(f.d);H=q//h
  assert H*h==q
 pp=[f.n*(H//f.d) for f in vec]
 assert all(f.d * p == H * f.n for p,f in zip(pp,vec))
 return pp,H
Fcoeffs=[-1,20,-120,300,-330,132]
marker=[]
for n in range(1,7):
 F=lambda z:Fcoeffs[n-1]*(z/y)**n
 de=F(2)/J(Rat(2));dx=F(x)/J(x);dm=lambda z:de+(z-2)*(dx-de)/(x-2)
 q1=4*(F(1)-J(Rat(1))*dm(Rat(1)));qy=-ky*dm(y)/uy
 Am=lambda z:q1*(z-x)*(z-y)/((1-x)*(1-y))+qy*(z-1)*(z-x)/((y-1)*(y-x))
 m=Am(b)*gb/(b-x)+dm(b)*kb-F(b);marker.append(m)
mp,md=common(marker)
def mulZ(pol,x):
 out=[Rat() for _ in range(len(pol)+1)]
 for i,c in enumerate(pol):out[i]-=x*c;out[i+1]+=c
 return out
cards=[]
for i,f in enumerate(clocks):
 pol=[Rat(0),1/f]
 for j,h in enumerate(clocks):
  if i!=j:pol=[c/(f-h) for c in mulZ(pol,h)]
 cards.append(pol)
# e and f exact coefficients in source-variable Z.
e=[];f=[]
for j in range(6):
 e.append(sum((((q-y)*gg)*card[j] for q,gg,card in zip(clocks,gs,cards)),Rat()))
 f.append(sum(((q*kk-y*ky*gg/gy)*card[j] for q,kk,gg,card in zip(clocks,ks,gs,cards)),Rat()))
ep,ed=common(e);fp,fd=common(f)
# Homogenized B substitution. After this step only denominators, or factors dividing them, may be cancelled.
C=Ctx.get(('Y','R'));yy,rr=C.gens();one=C.constant(1);zero=C.constant(0)
cn=-from_sym(C0,(Y,R),C);cd=from_sym(C1,(Y,R),C)
# common B powers absorb all polynomial degrees in each vector incl denominator.
def sub_group(pp,dd):
 m=max(int(p.degrees()[0]) for p in pp+[dd]);bp=[cn**j for j in range(m+1)];dp=[cd**j for j in range(m+1)]
 def replace(p):
  a=[]
  for i in range(m+1):
   P=C.from_dict({(j,0):v for (h,j),v in p.to_dict().items() if i==h})
   if not P.is_zero():a.append(P*bp[i]*dp[m-i])
  return sum(a,zero)
 q=[replace(p) for p in pp];d=replace(dd);assert not d.is_zero()
 # exact divide by common factors ALSO in denominator only.
 h=d
 for p in q:
  h=h.gcd(p)
 qq,dd=[p//h for p in q],d//h
 assert all(a*h==b for a,b in zip(qq,q)) and dd*h==d
 return qq,dd
files={}
expected_degrees={"marker":(168,167,166,166,166,166),"e":(-1,34,34,33,32,31),"f":(-1,41,41,40,39,38)}
for name,pp,dd in [('marker',mp,md),('e',ep,ed),('f',fp,fd)]:
 p,d=sub_group(pp,dd)
 degs=tuple(int(q.degrees()[0]) for q in p)
 assert degs==expected_degrees[name],(name,degs)
 files[name]=([q.to_dict() for q in p],d.to_dict())
 print(f"Exact homogeneous fifth-label substitution, denominator-only cancellation, {name} numerator coefficient Y degrees: {degs}.")
Ebound,Fbound=[max(n+i for i,n in enumerate(expected_degrees[q]) if n>=0) for q in ("e","f")]
assert (Ebound,Fbound)==(36,43)
assert max(Ebound+1+Fbound,Fbound+1+Ebound)==80
print("Characteristic-zero degree upper bounds: marker 168, two-row adjoint determinant 80 (before any further cancellation).")
from flint import nmod_poly as Mod
for p in (1321,10000019):
 assert s.isprime(p)
 t=Mod([0,1],p);one=Mod([1],p);zero=Mod([0],p);iv=lambda n:pow(int(n)%p,-1,p);cv=lambda q:int(q.numerator)*iv(q.denominator)%p
 fx=132*t**5-330*t**4+300*t**3-120*t*t+20*t-1;nodes=sorted(int(z) for z,m in fx.roots() if m==1)
 assert fx.degree()==5 and len(set(nodes))==5 and 0 not in nodes and 1 not in nodes and iv(2) in nodes
 weights={}
 for q in [0,1]+nodes:
  P=one
  for u in [0,1]+nodes:
   if u!=q:P=P*(t-u)*iv(q-u)
  weights[q]=sum(int(P[j])*iv(j+1) for j in range(7))%p
 assert all(weights[q] for q in weights)
 assert all(sum(weights[q]*pow(q,j,p) for q in weights)%p==iv(j+1) for j in range(12))
 count=0
 for w,z2 in permutations(nodes,2):
  r=z2*iv(w)%p
  def specialize(d):return sum((cv(c)*pow(r,j,p)*t**i for (i,j),c in d.items()),zero)
  M,Md=files['marker'];M=sum((specialize(q)*pow(w,i,p) for i,q in enumerate(M,1)),zero)
  assert M.degree()==168
  E,Ed=files['e'];F,Fd=files['f'];ep,fp=[list(map(specialize,q)) for q in (E,F)]
  def ev(poly,a):return sum((v*(a*t)**j for j,v in enumerate(poly)),zero)
  def inte(poly,a):return sum((v*(a*t)**(j+1)*iv(j+1) for j,v in enumerate(poly)),zero)
  for z3,z4,z5 in permutations([a for a in nodes if a not in (w,z2)]):
   tau=(1+z5)*iv(2)%p
   fac=lambda z:weights[z]*(1-z)*(z-tau)*(z-z4)*(z-z5)%p
   S=[sum((fac(z)*inte(pol,z*iv(w)%p) for z in (w,z2,z3)),zero) for pol in (ep,fp)]
   N=S[0]*ev(fp,r)-S[1]*ev(ep,r)
   assert N.degree()==80 and N.gcd(M)==one,(p,w,z2,z3,z4,z5)
   count+=1
 assert count==120
 print(f"{p}: all {count} fixed-node orders, exact raw degree pair (168,80), gcd one; no guard saturation or additional modular cancellation.")
print("Both-nonfixed ninth-repeat impossible by characteristic-zero resultant; preceding closures exclude the entire five-active, nonzero-quadratic, two-rank-two alternative only.")
