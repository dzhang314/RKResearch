from pathlib import Path
import sys,os
root=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(root/'erk12-nineteen-protected-four-four-neutral-complementary-paired-p-sixteen-complete'))
sys.path.insert(0,str(root/'erk12-nineteen-protected-four-four-nonneutral-stationary-three-canonical-exclusion'))
from lobatto import K,roots,monic
import elliptic as E
from itertools import combinations
T=E.T
def trim(l):
 while l and not l[-1]:l.pop()
 return l
def plus(a,b):return trim([(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b)))])
def scale(a,b):return trim([x*b for x in a])
def mult(a,b):
 if not a or not b:return []
 h=[0]*(len(a)+len(b)-1)
 for i,u in enumerate(a):
  for j,v in enumerate(b):h[i+j]+=u*v
 return trim(h)
def val(p,x):
 a=0
 for g in p[::-1]:a=a*x+g
 return a
def mn(xs):
 r=[E.ONE]
 for x in xs:r=mult(r,[-x,E.ONE])
 return r
def JJ(p):return [E.ZERO]+[E.P(v).div(E.P(j+1)) for j,v in enumerate(p)]
def linear(p,x):
 r=[E.ZERO]*(len(p)-1);r[-1]=p[-1]
 for i in range(len(r)-2,-1,-1):r[i]=p[i+1]+x*r[i+1]
 assert not p[0]+x*r[0];return trim(r)
def det(al):
 if len(al)==1:return al[0][0]
 return sum(((-1)**i*v*det([r[:i]+r[i+1:] for r in al[1:]]) for i,v in enumerate(al[0])),0)
def cut(f,g):
 while f.deg()>0:
  h=f.gcd(g)
  if not h.deg():break
  f=f.div(h)
 return f
def setup(aa,ee,ms,kind):
 a=E.P(aa);e=E.P(ee);mus=list(map(E.P,ms));pm=mn(mus);p0=pm[0];pts=mus+[a];x=[E.ZERO,E.ONE]
 t=a.div(E.P(2)) if kind in ('repeat','first','infty') else T;sig=2*t if kind=='double' else (T if kind=='repeat' else t)
 if kind in ('repeat','double'):
  D2=mn([t,sig]);D=mult(D2,mn([E.ZERO,a]));den=p0*a*sig;extra=[val(pm,t)]
  def Q(N):return scale(mn([a,sig]),N[0])
 else:
  assert kind in ('first','infty');h=[E.ZERO,E.ZERO,2*E.ONE.div(t**2),-E.ONE.div(t**3)]
  if kind=='first':
   mden=val(h,T);mnum=val(pm,T);D2=linear(plus(scale(pm,mden),scale(h,-mnum)),T)
  else:
   mden=E.ONE;mnum=-t**3;D2=plus(pm,scale(h,-mnum))
  D=mn([E.ZERO,E.ZERO,a,a]);delta=val(pm,sig)*mden-mnum
  den=p0*a*sig*(sig-a)*delta
  def Q(N):return plus(scale(mn([a,sig]),(sig-a)*delta*N[0]),scale(mn([E.ZERO,a]),p0*a*mden*val(N,sig)))
  extra=[mden,mnum,delta]
 T1=JJ(D);B=JJ(T1);Fs=[]
 for i in range(3):
  N=[E.ZERO]*i+mult(D2,[-a,E.ONE]);Fs.append(JJ(plus(scale(N,den),scale(mult(pm,Q(N)),-1))))
 M=[[val(g,r) for r in pts] for g in [*Fs,B]];h=det(M)
 gg=[sig,sig-a,t,D2[-1],*[val(D2,r) for r in pts],den,val(T1,a),val(pm,sig),*extra]
 return t,sig,D2,D,T1,B,Fs,gg,h
if __name__=='__main__':
 for ie,ia in ((0,1),(0,2),(0,4),(4,0)):
  e,a=roots[ie],roots[ia];mu=[z for k,z in enumerate(roots) if k not in (ie,ia)]
  for kind in ['repeat','double','first','infty']:
   t,sig,D2,D,T1,B,Fs,gg,h=setup(a,e,mu,kind)
   k=h
   for g in gg:k=cut(k,g)
   assert k.deg()=={'repeat':3,'double':5,'first':1,'infty':0}[kind]
   print(ie,ia,kind,'raw degree',h.deg(),'after guards',k.deg(),flush=True)
  from fixed import do
  do(ie,ia)
