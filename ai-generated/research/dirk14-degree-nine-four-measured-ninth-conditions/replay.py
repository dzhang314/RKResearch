from contextlib import redirect_stdout
from io import StringIO
from os import environ
from pathlib import Path
from runpy import run_path
from fractions import Fraction
from hashlib import sha256
from functools import lru_cache
from math import prod
from flint import arb,arb_mat as M
src=Path(environ.get('RK_RESEARCH_DIR',Path(__file__).resolve().parents[1]))/'dirk14-thirteen-old-degree-eight-pure-inlet'
assert sha256((src/'SHA256SUMS').read_bytes()).hexdigest()=='f1253bd8207c6a6b7ff6629dceabab860a2eb7f46e152839743034cf8b3428a0'
for line in (src/'SHA256SUMS').read_text().splitlines():
 h,f=line.split(maxsplit=1);assert sha256((src/f).read_bytes()).hexdigest()==h
buf=StringIO()
with redirect_stdout(buf):D0=run_path(str(src/'replay.py'))
assert buf.getvalue()==(src/'expected.txt').read_text()
prev=D0['previous'];bb,Z,O,Q,dot,nz,tree,tr,form=[D0[k]for k in ('bb','Z','O','Q','dot','nz','tree','tr','form')]
class V:
 def __init__(self,x,g=None):
  if isinstance(x,V):self.x,self.g=x.x,x.g
  else:self.x=x if isinstance(x,arb)else bb(x);self.g=g if g is not None else [Z,Z,Z]
 def __add__(self,y):
  y=V(y);return V(self.x+y.x,[a+b for a,b in zip(self.g,y.g)])
 __radd__=__add__
 def __neg__(self):return V(-self.x,[-a for a in self.g])
 def __sub__(self,y):return self+-V(y)
 def __rsub__(self,y):return V(y)+-self
 def __mul__(self,y):
  y=V(y);return V(self.x*y.x,[self.x*b+y.x*a for a,b in zip(self.g,y.g)])
 __rmul__=__mul__
 def __truediv__(self,y):
  y=V(y);z=self.x/nz(y.x);return V(z,[(a-z*b)/y.x for a,b in zip(self.g,y.g)])
 def __rtruediv__(self,y):return V(y)/self
 def __pow__(self,k):
  if not k:return V(1)
  return V(self.x**k,[k*self.x**(k-1)*a for a in self.g])
def val(p,x):return sum((c*x**i for i,c in enumerate(p)),V(0))
def integ(p,x):return sum((c*x**(i+1)/(i+1)for i,c in enumerate(p)),V(0))
def patch(p,q,s):return [a+s*b for a,b in zip(p,q)]
def pwr(k):return [V(int(k==i))for i in range(8)]
def j(x):return x*val([V(i)for i in (1,-27,225,-825,1485,-1287,429)],1-x)
def j5(x):return x*val([V(i)for i in (-1,20,-120,300,-330,132)],1-x)
def phi_tree(A):
 @lru_cache(None)
 def phi(t):
  if not t:return [O]*len(A)
  return [prod(row,start=O)for row in zip(*([dot(L,phi(v))for L in A]for v in t),strict=True)]
 return phi
def extract(B):
 l=prev['lam'];c=[a*l for a in B['C9']];A=[[a*l for a in L]for L in B['A'][:9]];phi=phi_tree(A)
 F=[];tf=[]
 for n in range(1,7):
  for t in tree['trees'](n):
   F.append([a-bb(Q(n,tree['den'](t)))*z**(n-1)for a,z in zip(phi(t),c)])
   tf.append((n,t))
 rk,ids,_,_=form(F,k=4);assert rk==4
 F=[F[i]for i in ids[:4]];tf=[tf[i]for i in ids[:4]]
 cp=lambda n:[a**n for a in c]
 apply=lambda f:[dot(L,f)for L in A]
 h=[a-b/3 for a,b in zip(apply(cp(2)),cp(3))]
 d=[a*b for a,b in zip(cp(3),h)];cd=[a*b for a,b in zip(c,d)]
 Ks=M(tr([cp(i)for i in range(5)]+F));nz(Ks.det())
 dec=lambda f:[V(v[0])for v in Ks.solve(M([[a]for a in f])).tolist()[:5]]+[V(0)]*3
 p=list(map(dec,[cp(5),cp(6),d,cd,cp(7)]))
 f8=[V(apply(cd)[7]),V(apply(cp(7))[7]-c[7]**8/8)]
 return locals()
def gates(x,bank,meta=False):
 u,v,w=[V(c,[O if i==k else Z for i in range(3)])for k,c in enumerate(x)]
 h,p,f8=V(bank['c'][7]),bank['p'],bank['f8']
 powers=[5,6,0,0,7];dummy=lambda k,a: a**k if k else V(0)
 W5=patch(pwr(5),p[0],-1)
 s0=(u**6/6-integ(p[0],u))/val(W5,u)
 a10=[];p5=[]
 for i,k in enumerate(powers):
  ev=dummy(k,u)-val(p[i],u)
  p5.append(patch(p[i],W5,ev/val(W5,u)));a10.append(integ(p[i],u)+s0*ev)
 kap=(a10[1]-u**7/7)/j(u);eta=a10[2]/j(u)
 W6=patch(pwr(6),p5[1],-1)
 s1=(v**7/7+kap*j(v)-integ(p5[1],v))/val(W6,v)
 a11=[];p6=[]
 for i,k in enumerate(powers):
  ev=dummy(k,v)-val(p5[i],v)
  p6.append(patch(p5[i],W6,ev/val(W6,v)));a11.append(integ(p5[i],v)+s1*ev)
 s2=(integ(p6[2],w)+p6[2][6]*kap*j(w)-eta*j(w))/val(p6[2],w)
 H3=v*(v-h)*(v-u);H4=w*(w-h)*(w-u)*(w-v)
 out=[(a11[2]-eta*j(v))/H3*1000]
 for k in (3,4):
  powerr=lambda x:x**8/8 if k==4 else V(0)
  a=f8[k-3]/j5(h);b=(a10[k]-powerr(u)-a*j5(u))/j(u)
  m=((a11[k]-powerr(v)-a*j5(v))/j(v)-b)/(v-u)
  want=a*j5(w)+(b+m*(w-u))*j(w)
  act=integ(p6[k],w)+p6[k][6]*kap*j(w)+s2*(dummy(powers[k],w)-val(p6[k],w))-powerr(w)
  out.append((act-want)/H4*(100 if k==4 else 1000))
 if meta:return [e.x for e in (s0,s1,s2,kap,eta,val(W5,u),val(W6,v),val(p6[2],w),j(u),j(v))]
 return M([[a.x]for a in out]),M([a.g for a in out])
def certificate(bank):
 cc=[bb(s)for s in ('.5005664689594005','.318625081178729','.22114765171689552')]
 for _ in range(4):
  f,J=gates(cc,bank);off=J.solve(f);cc=[(a-off[i,0]).mid()for i,a in enumerate(cc)]
 r=bb('1e-38');box=[a+arb(0,r.upper())for a in cc]
 fc,J=gates(cc,bank);M0=J.inv();fbox,Jbox=gates(box,bank);B=M([[O if i==j else Z for j in range(3)]for i in range(3)])-M0*Jbox
 L=max(sum((abs(B[i,k]).upper()for k in range(3)),start=Z)for i in range(3))
 off=M0*fc;r0=max(abs(off[i,0]).upper()for i in range(3))
 assert L<bb('1e-8') and r0<r/10;assert r0+L*r<r
 return box,L,r0
def checked(x):
 assert 0 in x and abs(x).upper()<bb('1e-19'),x
def physical(bank,box):
 c=bank['c'].copy();A=[L.copy()for L in bank['A']];F=[L.copy()for L in bank['F']]
 s0,s1,s2,kap,eta,*guards=gates(box,bank,True)
 for x,sd in zip(box,[s0,s1,s2]):
  n=len(c);K=M([[t**i for t in c]for i in range(n-4)]+F)
  rhs=[x**(k+1)/(k+1)-sd*x**k for k in range(n-4)]
  if n==11:rhs[6]+=kap*j(V(x)).x
  r=K.solve(M([[a]for a in rhs+[Z]*4]))
  A.append([r[i,0]for i in range(n)]+[sd]);c.append(x)
  for a in F:a.append(Z)
 sel=(0,7,9,10,11);phi=phi_tree(A);cp=lambda k:[t**k for t in c];apply=lambda f:[dot(L,f)for L in A]
 low=[];E8=[];E9=[]
 for n in range(1,10):
  for t in tree['trees'](n):
   ff=[a-bb(Q(n,tree['den'](t)))*x**(n-1)for a,x in zip(phi(t),c)]
   if n<=7:
    low.append(ff)
    for i in sel:checked(ff[i])
   if n==8:
    for i in sel:checked(ff[i]-ff[9]/nz(j(V(c[9])).x)*j(V(c[i])).x)
   if n<=8:E8.append(ff)
   if n==9:E9.append(ff)
 assert (len(low),len(E8),len(E9))==(85,200,286)
 h=[a-t/3 for a,t in zip(apply(cp(2)),cp(3))];d=[a*b for a,b in zip(cp(3),h)];cd=[a*t for a,t in zip(c,d)]
 rho=[a-t/7 for a,t in zip(apply(cp(6)),cp(7))];r7=[a-t/8 for a,t in zip(apply(cp(7)),cp(8))];ad=apply(d)
 R=tr(F+[d,cd,rho,ad]);rank,ii,_,_=form(R,k=8)
 assert rank==8
 minor=M([R[i]for i in ii[:8]]);nz(minor.det())
 basis=lambda x:[j5(V(x)).x,j(V(x)).x,x*j(V(x)).x]
 V0=M([basis(c[i])for i in (7,9,10)]);weights=V0.transpose().solve(M([[a]for a in basis(c[11])]))
 def mismatch(ff):return ff[11]-sum((weights[j,0]*ff[i]for j,i in enumerate((7,9,10))),start=Z)
 for ff in [apply(cd),r7]:checked(mismatch(ff))
 fail1=mismatch(apply(rho));fail2=mismatch(apply(ad));nz(fail1);nz(fail2)
 assert bb('-4.90e-8')<fail1<bb('-4.89e-8') and bb('-1.33e-9')<fail2<bb('-4.8e-10')
 assert sum(0 not in mismatch(f)for f in E9)==48
 assert abs(minor.det())>bb('6e-35') and min(abs(x).lower()for x in guards)>bb('3e-6')
 return locals()
for i,B in enumerate(prev['BBS'],1):
 bank=extract(B);box,L,r0=certificate(bank)
 assert bb('.50056646')<box[0]<bb('.50056648') and bb('.31862508')<box[1]<bb('.31862509') and bb('.22114765')<box[2]<bb('.22114766')
 assert L<bb('2e-27') and r0<bb('4e-56')
 data=physical(bank,box)
 print(f'Seed {i}: independent 3-axis contraction, radius 1e-38 and Lipschitz < 2e-27; all grade-eight measured traces aligned.')
 print('All 286 original grade-nine trees replayed. rho7 and A(Cd) align; A(rho6) and A^2d fail; 48 original failures separated from zero.')
print('Both genuine size-eight span minors > 6e-35 in absolute value; four named size-nine profiles suffice on these measured coordinates, not an ordinary method.')
