from importlib.machinery import SourceFileLoader
from pathlib import Path
from flint import fmpq_poly as Q
from itertools import product
from math import factorial,comb
o=SourceFileLoader('sol',str(Path(__file__).resolve().parent.parent/'sdirk-eight-depth-seven-bilateral-thirteen-diagonals/shape.py')).load_module()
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

 def vv(t):return const(t)
 def sub(a,b):return add(a,scale(b,-1))
 def ps(a,b):
  cc=[zero]*(len(a)+len(b)-1)
  for i,t in enumerate(a):
   for j,w in enumerate(b):cc[i+j]=add(cc[i+j],mult(t,w))
  return cc
 def pa(a,b):return [add(a[i] if i<len(a) else zero,b[i] if i<len(b) else zero) for i in range(max(len(a),len(b)))]
 def pc(a,c):return [mult(t,c) for t in a]
 def diff(a,b):return pa(a,pc(b,[-u]))
 gi=inv(g);h=[vv(-1),gi];P=diff(diff(ps(h,h),pc(h,vv(2))),[one]);n2=pc(H([one],'NN'),mult(gi,gi));n3=pc(H([one],'NNN'),mult(mult(gi,gi),gi))
 def cut(site,row):
  X=sub(mult(site,gi),one);Z=scale(X,K(3)/2)
  assert len(gcd(G,X))==1
  A=pair(n2,row);B=pair(ps(h,n2),row)
  e=mult(sub(mult(Z,A),B),inv(sub(Z,X)));f=mult(sub(B,mult(X,A)),inv(sub(Z,X)));k=pair(n3,row)
  assert all(len(gcd(G,v))==1 for v in (e,f,k))
  ms=[];ds=[]
  for xx,zz in ((X,Z),(Z,X)):
   hj=pa(h,[scale(zz,-1)]);m0=pair(ps(ps(h,P),hj),row);m1=pair(ps(h,hj),row)
   d1=mult(xx,sub(xx,zz));d0=mult(d1,sub(sub(mult(xx,xx),scale(xx,2)),one));ms.append([m0,m1]);ds.append([d0,d1])
  kval=lambda q:sub(add(one,scale(q,2)),mult(q,q))
  aa=add(pair(ps(P,P),row),scale(add(mult(kval(X),e),mult(kval(Z),f)),4))
  quad=pa(pa(pc(ps(ms[0],ms[1]),aa),pc(ps(ds[0],ms[1]),scale(mult(e,e),4))),pc(ps(ds[1],ms[0]),scale(mult(f,f),4)))
  assert not quad[0] and len(gcd(G,quad[1]))==1 and len(gcd(G,quad[2]))==1
  beta=mult(scale(quad[1],-1),inv(quad[2]))
  return beta,quad
 fbe= cut(x,r);rbe=cut(sub(one,y),f)
 print('original field degree',d,'both true donor quadratics factor as beta times a unit-slope linear; both nonzero roots are units in entire clock algebra')
 return G,A,B,C,x,y,fbe,rbe
