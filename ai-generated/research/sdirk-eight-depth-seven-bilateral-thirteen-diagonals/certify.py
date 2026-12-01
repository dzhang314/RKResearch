from importlib.machinery import SourceFileLoader
from pathlib import Path
from flint import fmpq_poly as Q
from itertools import product
from math import factorial,comb
o=SourceFileLoader('sol',str(Path(__file__).with_name('shape.py'))).load_module()
def run(d):
 G,A,B,C=o.run(d);p=Q(o.pol['d'+str(d)]);K=lambda q:Q(q)%p;z=K(0);u=K(1);g=K(Q([0,1]))
 def vi(v):D,I,h=v.xgcd(p);assert D==1;return K(I)
 def trim(v):
  v=[K(a) for a in v]
  while v and not v[-1]:v.pop()
  return v
 def mul(a,b):
  v=[z]*max(0,len(a)+len(b)-1)
  for i,t in enumerate(a):
   for j,s in enumerate(b):v[i+j]+=t*s
  return trim(v)
 def plus(a,b):return trim([(a[i] if i<len(a) else z)+(b[i] if i<len(b) else z) for i in range(max(len(a),len(b)))])
 def scale(a,c):return trim([q*c for q in a])
 def quo(a,b):
  a=trim(a);q=[z]*max(0,len(a)-len(b)+1);v=vi(b[-1])
  while len(a)>=len(b):k=len(a)-len(b);q[k]=K(a[-1]*v);a=plus(a,[z]*k+scale(b,-q[k]))
  return trim(q),a
 def gcd(a,b,w=False):
  v0=[u];v1=[]
  while b:
   r,a1=quo(a,b);a,b=b,a1;v0,v1=v1,plus(v0,scale(mul(r,v1),-1))
  v=vi(a[-1]);return scale(v0,v) if w else scale(a,v)
 red=lambda a:quo(a,G)[1] if a else [];add=lambda a,b:red(plus(a,b));mult=lambda a,b:red(mul(a,b));inv=lambda a:gcd(a,G,True)
 def const(a):return red([K(a)])
 g=const(g);one=const(1);x=red([z,u]);y=mult(scale(add(const(C),mult(const(A),x)),-1),inv(add(x,const(B))));zero=[]
 from functools import lru_cache
 def ops(op,poly,clock=None):
  b=[zero]*(len(poly)+1)
  for j,h in enumerate(poly):
   if op=='N':b[j]=add(b[j],mult(h,scale(g,-1)));b[j+1]=add(b[j+1],scale(h,K(1)/(j+1)))
   if op=='C':b[j+1]=add(b[j+1],h)
  return b
 def H(poly,w):
  for t in w:poly=ops(t,poly)
  return poly
 def integ(poly):return red(sumarr([scale(h,K(1)/(j+1)) for j,h in enumerate(poly)]))
 def sumarr(qs):
  v=[]
  for f in qs:v=add(v,f)
  return v
 def prof(site):
  D=H([one],'NN');C=H(D,'C');L=H(D,'N');pr=[add(v,mult(scale(site,-1),w)) for v,w in zip(C,D+[zero])];a=mult(integ(H(pr,'NNNN')),inv(integ(H(L,'NNNN'))));return [add(t,scale(mult(a,w),-1)) for t,w in zip(pr,L)]
 f=prof(x);r=prof(add(one,scale(y,-1)))
 def pair(a,b):return sumarr([scale(mult(t,s),K(factorial(i)*factorial(j))/factorial(i+j+1)) for i,t in enumerate(a) for j,s in enumerate(b)])
 J0,J1,J2=pair(f,r),pair(H(f,'N'),r),pair(H(f,'C'),r)
 rigid=len(gcd(gcd(G,J0),J2))-1;assert rigid=={5:0,7:2,17:0,28:1}[d] and not J1
 print('original delayed (identity,N,C) separation',d,'complete surviving phase degree',rigid)
 return G,A,B,C,J0,J2
if __name__=='__main__':
 for d in [5,7,17,28]:run(d)
 f=o.z.old['realCertificates'];assert [len(f['d'+str(d)]['isolators']) for d in [7,28]]==[3,10]
 print('3+10=13 real diagonals; only d7 (at most two clock phases) and d28 (at most one)')
