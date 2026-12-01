"""Exact truncated Taylor expansions in the original number fields and all-embedding tangent tests."""
from base import *
z0=Q([]);o=Q([1])
def jetA(d,f,B0):
 # Taylor coefficients at the ORIGINAL root r of f, t=1/g, sigma=1+r+z+y, pi=r+z.
 dg=max(i for i,j,k in d);nmax=max(j for i,j,k in d);x=Z([0,1]);L=[(1+x)**j for j in range(nmax+1)];asc={}
 for(i,j,k),c in d.items():
  t=int(dg-i);j,k=int(j),int(k)
  if t>B0:continue
  for l in range(min(j,B0-t)+1):
   a=asc.setdefault((t,l),{});v=int(c)*comb(j,l)
   for b,b0 in enumerate(L[j-l]):a[k+b]=a.get(k+b,0)+v*int(b0)
 q=Q(f);out={}
 for(t,l),a in asc.items():
  n0=max(a)
  for k in range(B0-t-l+1):
   l0=Q([a.get(i,0)*comb(i,k)for i in range(k,n0+1)])%q
   if not l0.is_zero():out[t,l,k]=l0
 return out
class NF:
 def __init__(self,f):
  self.f=Q(f);self.n=Z(f).degree()
 def m(self,a,b):return (a*b)%self.f
 def inv(self,a):
  g,w,v=a.xgcd(self.f);assert g.is_one();return w
 def mon(self,a,b,n):
  w=[o]
  for i in range(n):w.append(self.m(w[-1],a))
  return w
 def eval(self,a,h,p):
  l=a.numer();d=int(a.denom());assert d%p;return F(list(map(int,l)),p)*pow(d,-1,p)%h
 def reduce(self,a,h,p,K):
  z=self.eval(a,h,p);r=so.oldf.coord(K,h,p);return sum((int(c)*r**i for i,c in enumerate(z)),K(0))
 def gcd(self,a,b):
  trim=lambda c: c[:max((i+1 for i,v in enumerate(c)if not v.is_zero()),default=0)]
  a,b=trim(a),trim(b)
  while b:
   h=self.inv(b[-1]);b=[self.m(t,h)for t in b]
   while len(a)>=len(b):
    r=a[-1];d=len(a)-len(b)
    for i in range(len(b)-1):a[i+d]-=self.m(r,b[i])
    a.pop()
   a,b=b,trim(a)
  if not a:return a
  h=self.inv(a[-1]);return[self.m(t,h)for t in a]
def groups(ds):
 r={}
 for k,(D,w)in ds.items():
  if not w:raise ArithmeticError('insufficient Taylor precision '+k+' '+str(D))
  n=min(sum(c)for c in w);r[k]=(n,{c:v for c,v in w.items()if sum(c)==n})
 return r
def cone(K,fs):
 gr=groups(fs);nw=next(n for n,(d,w)in gr.items()if d==1 and (0,0,1)in w);G=gr[nw][1];iv=K.inv(G[0,0,1]);a=-K.m(G.get((1,0,0),z0),iv);b=-K.m(G.get((0,1,0),z0),iv)
 largest=max(m for m,w in gr.values());aa=K.mon(a,0,largest);bb=K.mon(b,0,largest);pq=[]
 for n,(d,W)in gr.items():
  f=[z0 for _i in range(d+1)]
  for(i,j,k),v in W.items():
   for t in range(k+1):f[t+j]+=K.m(K.m(v,aa[k-t]),bb[t])*comb(k,t)
  pq.append((n,d,f))
 exact=[]
 for n,d,f in pq:
  if f:exact=K.gcd(exact,f)
 zeros=True
 for h,m in F(list(map(int,Z(K.f.numer()))),p).factor()[1]:
  assert m==1;E=so.oldf.openfield(h,p);P=FF(E);v=K.reduce(G[0,0,1],h,p,E);assert not v.is_zero();gg=P.zero();inf=True
  for n,d,f in pq:
   t=P([K.reduce(q,h,p,E)for q in f]);gg=gg.gcd(t)
   if t.degree()==d:inf=False
  print('residue',h.degree(),'complete affine tangent gcd',gg.degree(),'infinity',inf,flush=True);assert not inf
  if not gg.is_one():zeros=False
  er=P([K.reduce(q,h,p,E)for q in exact]);assert er.degree()==len(exact)-1 and er.gcd(gg).degree()==gg.degree()
 if zeros:return []
 k=len(exact)-1;assert k>0
 y=-exact[-2]/k;expect=[comb(k,i)*K.mon(-y,0,k)[k-i]for i in range(k+1)];assert expect==exact
 z=a+K.m(b,y);print('unique common slope m=',k,'coordinate denominators bits',int(y.denom()).bit_length(),int(z.denom()).bit_length(),flush=True)
 return [(y,z)]
def apply(K,fs,a,b):
 gr=groups(fs);out={};m0=max(q for q,s in fs.values());as0=K.mon(a,0,m0);bs=K.mon(b,0,m0)
 for n,(D,w)in fs.items():
  o0=gr[n][0];D1=D-o0;w1={}
  for(i,j,k),c in w.items():
   h=i+j+k-o0
   if h>D1:continue
   for x in range(min(j,D1-h)+1):
    v=K.m(c,as0[j-x])*comb(j,x)
    if v.is_zero():continue
    for y in range(min(k,D1-h-x)+1):
     y0=h,x,y;zz=K.m(v,bs[k-y])*comb(k,y);w1[y0]=w1.get(y0,z0)+zz
  out[n]=D1,{kv:z for kv,z in w1.items()if not z.is_zero()}
 return out
