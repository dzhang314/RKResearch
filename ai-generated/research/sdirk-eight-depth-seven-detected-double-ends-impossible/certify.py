from pathlib import Path
from importlib.machinery import SourceFileLoader
from flint import nmod_poly as NP
from itertools import product
from functools import lru_cache
from math import factorial

import numpy as np
o=SourceFileLoader('quad',str(Path(__file__).with_name('quadratics.py'))).load_module()
def side(p,g,clk,other,check=False):
 v=lambda t:pow(int(t)%p,-1,p);one=NP([1],p);y=NP([0,1],p);gi=v(g);h=gi*y-1;half=v(2);n=lambda q:q.integral()-g*q;rd=lambda q:int(q.integral()(1))
 def prof(c):
  n2=n(n(one));pr=(y-c)*n2;k=n(n2);A=pr;B=k
  for _ in range(4):A=n(A);B=n(B)
  return pr-(rd(A)*v(rd(B))%p)*k
 r=prof(1-other)(1-y);L=lambda q:rd(q*r);X=(clk*gi-1)%p;Z=3*X*half%p;assert X and Z and X!=Z
 P=h*h-2*h-1;n2=n(n(one))*gi**2;n3=n(n(n(one)))*gi**3;e=(Z*L(n2)-L(h*n2))*v(Z-X)%p;f=(L(h*n2)-X*L(n2))*v(Z-X)%p;k=L(n3);assert e and f and k
 def aff(fun):
  a=fun(0)%p;return NP([a,(fun(1)-a)%p],p)
 ms=[];ds=[]
 for a,b in [(X,Z),(Z,X)]:
  ms.append(aff(lambda t:L(h*(P+t)*(h-b))));ds.append(aff(lambda t:a*(a*a-2*a-1+t)*(a-b)))
 A=(L(P*P)+4*((1+2*X-X*X)*e+(1+2*Z-Z*Z)*f))%p
 U=A*ms[0]*ms[1]+4*e*e*ds[0]*ms[1]+4*f*f*ds[1]*ms[0];assert U.degree()==2
 rez=U.roots();assert len(rez)==2 and any(int(z)==0 for z,m in rez)
 def original(bt):
  M=[int(a(bt))*v(int(b(bt)))%p for a,b in zip(ms,ds)];assert all(M)
  D=NP([bt-1,-2,1],p).roots();assert len(D)==2 and all(int(k) for k,n in D)
  a,b=sorted(int(w) for w,k in D);hh=np.array([0,a,b,X,Z]);assert len(set(hh))==5
  H2=e*v(M[0])%p;H3=f*v(M[1])%p;J3=k*v(M[1])%p;K=J3*v(H2)%p;assert K
  nn=np.zeros((5,5),dtype=np.int64);nn[1,0]=a;nn[2,0]=b
  for j,Y,W in [(3,H2,0),(4,H3,J3)]:
   t=K if j==4 else 0;yu=(Y-t*X)%p;zu=((hh[j]*Y+W)*half-t*X**2)%p;de=v(a*b*(b-a));ra=de*(b*b*yu-b*zu)%p;rb=de*(a*zu-a*a*yu)%p;nn[j,:4]=[(hh[j]-ra-rb-t)%p,ra,rb,t]
  return hh,nn
 return [(int(z),*original(int(z))) for z,_ in rez]
def rank(M,p):
 A=M.copy()%p;perm=list(range(len(A)));j=0;piv=[];rows=[]
 for i in range(A.shape[1]):
  k=next((k for k in range(j,len(A)) if A[k,i]),None)
  if k==None:continue
  A[[k,j]]=A[[j,k]];perm[k],perm[j]=perm[j],perm[k];v=pow(int(A[j,i]),-1,p);A[j]=(v*A[j])%p
  # apply all rows simultaneously, correction to pivot itself
  col=A[:,i].copy();col[j]=0;A=(A-col[:,None]*A[j])%p
  piv.append(i);rows.append(perm[j]);j+=1
 return A,piv,rows
def assembly(p,g,early,rear):
 u,h,N=early;v,yy,M=rear;hh=(pow(g,-1,p)-2-yy)%p;O=np.ones(5,dtype=np.int64);z=[]
 @lru_cache(None)
 def fr(w):
  if not w:return O
  a=fr(w[:-1]);return (h*a if w[-1]=='H' else N@a)%p
 @lru_cache(None)
 def ba(w):
  if not w:return O
  a=ba(w[1:]);return (hh*a if w[0]=='H' else M@a)%p
 @lru_cache(None)
 def targ(w):
  q=NP([1],p);y=NP([0,1],p);gi=pow(g,-1,p)
  for j in w:q=(gi*y-1)*q if j=='H' else gi*q.integral()-q
  return int(q.integral()(1))
 words=[''.join(f) for k in range(8) for f in product('HN',repeat=k)]
 for w in words:
  m=np.zeros((5,5),dtype=np.int64)
  for i,a in enumerate(w):
   if a=='N':m+=np.outer(ba(w[i+1:]),fr(w[:i]))
  z.append([*fr(w),*ba(w),*m.flatten(),targ(w)])
 A,P,idx=rank(np.array(z,dtype=np.int64),p)
 if P[-1]==35:raise AssertionError('inconsistent weighted linear solution; unexpected receipt')
 assert len(P)==35
 e=A[:35,-1];b=e[:10];T=e[10:].reshape(5,5)
 if v==0:
  assert int(b[0])!=0
  return dict(kind='source',b=list(map(int,b)),pivotWords=[words[i] for i in idx])
 assert all(b[5:]);Nf=np.zeros((10,10),dtype=np.int64);Nf[:5,:5]=N
 for i in range(5):
  bi=pow(int(b[5+i]),-1,p);Nf[5+i,:5]=T[i]*bi%p
  for j in range(5):Nf[5+i,5+j]=M[j,i]*b[5+j]*bi%p
 Af=(g*(np.eye(10,dtype=np.int64)+Nf))%p;oh=np.ones(10,dtype=np.int64);c=np.hstack([h,hh]);assert list(Af@oh%p)==list((g*(c+1))%p)
 ac=Af@(Af@oh%p)%p;err=(20*int(b@(ac*ac%p))-1)%p;assert err
 return dict(kind='order5',b=list(map(int,b)),ac=list(map(int,ac)),res=err,pivotWords=[words[i] for i in idx])

def run(d,p,g):
 G,A,B,C,X,Y,FB,RB=o.run(d)
 Kpol=o.o.pol['d'+str(d)];dq=NP(Kpol,p);assert dq.degree()==d and int(dq(g))==0 and int(dq.derivative()(g))
 def sp(q):return sum(int(t.p)*pow(int(t.q)%p,-1,p)*pow(g,i,p) for i,t in enumerate(q))%p
 f=NP(list(map(sp,G)),p);roots=f.roots();assert len(roots)==len(G)-1 and all(m==1 for _,m in roots)
 rec=[]
 for x,_ in sorted(roots,key=lambda z:int(z[0])):
  x=int(x);ev=lambda h:int(NP(list(map(sp,h)),p)(x)); assert (x+sp(B))%p; y=ev(Y);assert int(ev(X))==x;ef=ev(FB[0]);er=ev(RB[0]);assert ef and er
  for h in [FB,RB]:
   assert ev(h[1][0])==0 and ev(h[1][1]) and ev(h[1][2])
  forward=side(p,g,x,y);rear=side(p,g,1-y,1-x);assert set(z[0] for z in forward)=={0,ef} and set(z[0] for z in rear)=={0,er}
  def ser(v):return [int(v[0]),list(map(int,v[1])),[list(map(int,z)) for z in v[2]]]
  rr=[]
  for z in rear:
   e=next(q for q in forward if q[0]==ef);res=assembly(p,g,e,z);rr.append(dict(front=ser(e),rear=ser(z),check=res))
  rec.append(dict(d=d,p=p,g=g,x=x,y=y,frontBeta=ef,rearBeta=er,results=rr))
  print('complete field/clock phase',d,p,g,x,y,'both integral donor pairs, invertible 35-word weighted system; zero reverse beta gives nonzero original b0, live reverse beta fails order five')
 return rec
if __name__=='__main__':
 import json,os
 r=run(7,449,335)+run(28,103,84);s=json.dumps(r,sort_keys=True,separators=(',',':'))+'\n';j=Path(__file__).with_name('controls.json')
 if os.environ.get('RK8_EMIT')=='1':j.write_text(s)
 else:assert j.read_text()==s
