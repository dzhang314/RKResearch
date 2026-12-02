"""Integer five-node interpolation, original physical head taps and an independently enumerated graded support cut."""
from fractions import Fraction as F
from math import comb,isqrt
from itertools import product
def physical(p,q,example):
 iv=lambda a:pow(int(a)%p,-1,p);T=(7*q+2)%p;t=2*q%p;c=3*q%p
 u,v=[x for x in range(p)if (x*x-2*x-1)%p==0]
 def mul(a,b):
  out=[0]*(len(a)+len(b)-1)
  for i,x in enumerate(a):
   for j,y in enumerate(b):out[i+j]=(out[i+j]+x*y)%p
  return out
 def integ(f,n):
  f=f[:]
  for _ in range(n):f=[(u-v)%p for u,v in zip([0]+[x*iv(i+1)for i,x in enumerate(f)],f+[0])]
  return sum(x*pow(T,i,p)*iv(i+1)for i,x in enumerate(f))%p
 def read(P,n):
  f=[0]*len(P)
  for j,x in enumerate(P):
   for i in range(j+1):f[i]=(f[i]+x*comb(j,i)*(-1)**(j-i))%p
  return integ(f,n)
 model=[1]
 for x in (u,v,t):model=mul(model,[-x,1])
 poles=[z for z in range(p)if not read(mul(model,[-z,1]),4)];assert len(poles)==1 and poles[0]not in(u,v,t,c)
 z=example;hs=[u,v,t,z,c];assert len(set(hs))==5 and z not in poles
 weights=[]
 for j,h in enumerate(hs):
  P=[1];den=1
  for k,k0 in enumerate(hs):
   if j!=k:P=mul(P,[-k0,1]);den=den*(h-k0)%p
  weights.append(read(P,4)*iv(den)%p)
 for j in range(5):assert sum(a*pow(x,j,p)for x,a in zip(hs,weights))%p==read([0]*j+[1],4)
 p2=lambda x:(1+2*x-x*x)*iv(2)%p
 head=[[0]*6 for _ in range(6)];head[1][0]=u;head[2][0]=v
 def pair(W,G):
  a=(v*W-G)*iv(u*(v-u))%p;b=(G-u*W)*iv(v*(v-u))%p
  assert (a*u+b*v-W)%p==0 and (a*u*u+b*v*v-G)%p==0;return a,b
 for i,s in ((3,t),(4,z)):
  Y=-p2(s)%p;Q=s*Y*iv(2)%p;a,b=pair(Y,Q);head[i][:3]=[(s-a-b)%p,a,b]
 Yt=-p2(t)%p;lam=read([1],7);S=lam*iv(weights[-1]*Yt)%p
 y=-p2(c)%p;w=(c*y+S*Yt)*iv(2)%p
 a,b=pair(y-S*t,w-S*t*t);head[5]=[(c-a-b-S)%p,a,b,S,0,0]
 h=[sum(r)%p for r in head];hop=lambda a:[sum(k*y for k,y in zip(r,a))%p for r in head];H=lambda a:[k*y%p for k,y in zip(h,a)]
 Nh=hop(h);d=[(p2(x)+y)%p for x,y in zip(h,Nh)];assert d==[iv(2),0,0,0,0,0]
 F3=hop(Nh);assert weights[-1]*F3[5]%p==lam and F3[5] and head[3][0]
 assert [2*j%p for j in hop(H(h))]==[(u+v)%p for u,v in zip(F3,H(Nh))]
 print('direct place',p,q,'single forbidden z',poles[0],'example z',z,'five readings',weights,'actual on2 skip/on3 tap',head[3][0],S)
 return p,poles[0],weights,head[3][0],S
def support():
 n=0
 for k in range(1,7):
  for ell in range(1,k+1):
   fr=[(j,7-j,'on') for j in range(8)]+[(j,6-j,'off')for j in range(ell,k)]+[(j,7-j,'other')for j in range(1,7)if j not in range(ell,k+1)]
   assert len(fr)==13
   for j in range(ell,k):
    sites=[(f,r,t)for f,r,t in fr if f>=j and r>=6-j]
    assert sorted((f,r,t)for f,r,t in sites)==sorted([(j,7-j,'on'),(j,6-j,'off'),(j+1,6-j,'on')]);n+=1
 print('all 21 actual height profiles; off-vertex isolation instances',n)
if __name__=='__main__':
 physical(383,311,7);physical(1151,37,11);support()
