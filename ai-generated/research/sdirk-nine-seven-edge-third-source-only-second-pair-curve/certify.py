"""Full published-cardinal tensor with independent x,y and no incident row divisions."""
from pathlib import Path
import sys,importlib.util,types
from math import factorial,comb
R=Path(__file__).resolve().parent.parent
pre=R/'sdirk-nine-seven-edge-third-free-second-clock-finite';sys.path.insert(0,str(pre))
import forms as om
import model as cm
from hull import mul,ev,fac
def head(q,u,x,y,cn,iv):
 o,I=cn(0),cn(1);T=7*q+2;c=3*q;a=4*q
 L=lambda j:[sum((cn(comb(j,t)*comb(t,k)*(-1)**(j-t))*iv(cn(factorial(t)))for t in range(k,j+1)),o)for k in range(j+1)]
 mm=[[sum((cn(comb(n,i)*comb(j,k)*(-1)**(n-i+j-k)*factorial(k))*iv(cn(factorial(i+k+1)))*T**(i+k)for i in range(n+1)for k in range(j+1)),o)for j in range(9-n)]for n in range(8)]
 def mu(n,f):return sum((a*b for a,b in zip(mm[n],f)),o)
 old=[u,2-u,x,y,c];U=fac(old[:4]);l3,l4=L(3),L(4);lam=mm[7][0];sc=mu(4,U)*iv(lam);P=mul([-c,I],l3);m0=mu(3,P);m1=mu(3,[o]+P);d=m1-a*m0
 z0=-mu(3,U)+sc*mu(3,l3);z1=-mu(3,[o]+U)+sc*mu(3,[o]+l3);j=(z1-a*z0)*iv(d);C=(z0-m0*j)*iv(lam)
 J=mul([-sc-c*j,j],l3);k=[aa+bb+C*cc for aa,bb,cc in zip(U,J,l4)];D=mu(2,[o]+k);Y=mu(2,[o,o]+k)
 def B(t):
  S=[t,-Y,D];rho=mu(2,mul(S,l4))*iv(lam);b=(mu(2,mul(S,P))-rho*m0)*iv(d);return [rho-a*b,b]
 return dict(L=L,m=mu,old=old,D=D,Y=Y,B=B,sc=sc,I=7*q)
def raw(q,u,x,y,cn,iv):
 O,I=cn(0),cn(1);g=head(q,u,x,y,cn,iv)
 # Reuse the literal public five individual cubic rows and corrected whole first mark; change only the five-site head.
 read=types.FunctionType(cm.gather.__code__,dict(cm.gather.__globals__,hull=lambda *_:(None,g)))
 def assess(tau):
  f,_,_=read(q,u,y,tau,cn,iv)
  old=g['old'];S=[tau,-g['Y'],g['D']];B=g['B'](tau);c=3*q;U=fac(old[:4]);Uc=ev(U,c);sc=g['sc'];L,M=g['L'],g['m'];l3=L(3);psi=lambda v:M(2,mul(S,v))-M(3,mul(B,v))
  def quart(E):
   rows=[];v=M(3,mul(E,l3));r0=psi(l3)
   for j,h in enumerate(old):
    if j==4:A=sc*v;b=sc*r0;g4=M(4,U)
    else:
     V=fac(old[:j]+old[j+1:4]);A=Uc*M(3,mul(E,V))-sc*v*ev(V,c);b=Uc*psi(V)-sc*r0*ev(V,c);g4=-ev(V,c)*M(4,mul([-c,I],V))
    l=7*q-h;ll=ev(L(2),l);W=ev(B,h)*A+ev(E,h)*b;s=ev(S,h);V=(2*l-(l-4)*ll)*W+3*ll*s*A;P0=4*l*W;P1=(l-4)*W-3*s*A;H=2*l*s*ev(E,h)*g4;La,Lb=ev(L(4),l),ev(L(4),h)
    rows.append([V,l*V,l**2*V,2*ll*H-La*P0,H-La*P1,-Lb*P0,-Lb*P1])
   return rows
  def tri(fn):
   a,b,c=[fn(e)for e in ([O,O,I],[I,O,I],[O,I,I])];return [[[v,w-v,t-v]for v,w,t in zip(d,e,f)]for d,e,f in zip(a,b,c)]
  return tri(f),tri(quart)
 tt=assess(O);tt1=assess(I)
 def pair(a,b):return [[[[v,w-v]for v,w in zip(k,l)]for k,l in zip(m,n)]for m,n in zip(a,b)]
 return pair(tt[0],tt1[0]),pair(tt[1],tt1[1])
def run():
 import field
 nf=field.nf;O=nf(0);I=nf(1)
 class Bi:
  def __init__(self,f=0):
   if isinstance(f,Bi):self.d=f.d
   elif isinstance(f,dict):self.d={k:t for k,t in f.items()if not t.is_zero()}
   else:
    t=nf(f);self.d={} if t.is_zero() else {(0,0):t}
  def __add__(self,a):
   a=Bi(a);d=self.d.copy()
   for k,t in a.d.items():d[k]=d.get(k,O)+t
   return Bi(d)
  __radd__=__add__
  def __neg__(self):return Bi({k:-t for k,t in self.d.items()})
  def __sub__(self,b):return self+-Bi(b)
  def __rsub__(self,b):return Bi(b)+(-self)
  def __mul__(self,b):
   b=Bi(b);r={}
   for (i,j),a in self.d.items():
    for (k,l),v in b.d.items():n=(i+k,j+l);r[n]=r.get(n,O)+a*v
   return Bi(r)
  __rmul__=__mul__
  def __pow__(self,n):
   a=self;b=Bi(1)
   while n:
    if n%2:b=b*a
    if n>1:a=a*a
    n//=2
   return b
  def __eq__(self,y):return not(self-Bi(y)).d
  def inverse(self):assert self.d.keys()=={(0,0)};return Bi(I/self.d[(0,0)])
  def is_zero(self):return not self.d
 x=Bi({(1,0):I});y=Bi({(0,1):I});q,u=Bi(field.q),Bi(field.u)
 t,Q=raw(q,u,x,y,Bi,Bi.inverse)
 from hashlib import sha256
 tok=sha256();nTerms=0
 for TT in (t,Q):
  for rr in TT:
   for cc in rr:
    for ee in cc:
     for ff in ee:
      for ij,co in sorted(ff.d.items()):tok.update((repr(ij)+':'+repr(co)+';').encode());nTerms+=1
      tok.update(b'|')
 print('raw exact K[x,y] tensor nonzero coefficient terms and digest',nTerms,tok.hexdigest(),flush=True)
 def drow(r):return tuple(max((k[z] for c in r for e in c for f in e for k in f.d),default=-1)for z in (0,1))
 def dr(r,h):return tuple(max((k[z] for c in r for e in c for k in e[h].d),default=-1)for z in (0,1))
 ds=[[drow(r) for r in H]for H in (t,Q)]
 assert ds==[[(3,3),(3,3),(7,3),(3,7),(3,3),(2,2)],[(3,3),(3,3),(8,3),(3,8),(2,2)]]
 assert all(dr(r,0)==drow(r) and dr(r,1)==tuple(n-1 for n in drow(r))for H in (t,Q)for r in H)
 print('T coefficient bidegrees',[[[dr(r,j) for j in (0,1)] for r in H]for H in (t,Q)],flush=True)
 print('original bidegrees',list(map(drow,t)),list(map(drow,Q)),flush=True)
 import json
 Z=json.loads((pre/'control.json').read_text())
 from flint import nmod_poly as NP
 from fractions import Fraction as F
 def reval(a,p,q,u,x,y):
  s=repr(a).replace(' ','').strip('()').replace('-','+-');v=0
  for t in s.split('+'):
   if not t:continue
   if 'a' in t:
    k,_,j=t.partition('a');k=k.rstrip('*');k='-1'if k=='-'else '1'if not k else k;n=1 if not j else int(j[1:])
   else:k,n=t,0
   k=F(k);v+=k.numerator*pow(k.denominator,-1,p)*pow((q+u)%p,n,p)
  return v%p
 for k,Fx in Z.items():
  p=int(k);q=Fx['q'];u=sorted(int(a)for a,e in NP([-1,-2,1],p).roots())[0];xx,yy=2*q%p,2
  def eva(f):return sum(reval(a,p,q,u,xx,yy)*pow(xx,i,p)*pow(yy,j,p) for (i,j),a in f.d.items())%p
  sc=eva(head(Bi(field.q),Bi(field.u),x,y,Bi,Bi.inverse)['sc']);factors=[(yy-3*q)%p]*3+[1,sc,1]
  for T,name in ((t,'F'),(Q,'Q')):
   for row,f,Rr in zip(T,factors,Fx[name]):assert f and [[[(eva(v)*pow(f,-1,p))%p for v in e]for e in c]for c in row]==Rr
  assert sum(len(z['f'])-1 for z in Fx['parts'])==60 and all(any(z['beta']) and any(z['unit'])for z in Fx['parts'])
  print('exact incident scalar-normalized full tensor equality with 60-root carrier at',p,q,xx,yy,'all stored beta and quartic units',all(any(i for i in z['beta'])and any(i for i in z['unit'])for z in Fx['parts']),flush=True)

 assert 240==5*10+5*20+3*30 and 60==720//(2*6)
 print('last-form common resultant block multidegrees 240 and 60; product-coordinate scaling 870; per variable cap',240*21+60*19-870)
if __name__=='__main__':run()
