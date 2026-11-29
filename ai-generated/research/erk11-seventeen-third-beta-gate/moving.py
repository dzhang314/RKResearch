from pathlib import Path
import sys
here=Path(__file__).resolve().parent;sys.path.insert(0,str(here.parent/'erk11-seventeen-released-twelfth'))
import next as nx
from replant import *
def sgn(v):
 if v==Z:return 0
 arr,d=v
 if not any(arr[1:]):return 1 if arr[0]>0 else -1
 bit=4 if any(arr[4:]) else 2 if any(arr[2:]) else 1
 a=norm([x if i<bit else 0 for i,x in enumerate(arr)],d);b=norm([arr[i+bit] if i<bit else 0 for i in range(8)],d)
 sa,sb=sgn(a),sgn(b);assert sb
 if not sa or sa==sb:return sb
 conj=tuple(-x if i&bit else x for i,x in enumerate(arr)),d;return sa*sgn(mul(v,conj))
def trim(a):
 a=list(a)
 while a and a[-1]==Z:a.pop()
 return a
def padd(a,b):return trim([add(a[i]if i<len(a)else Z,b[i]if i<len(b)else Z)for i in range(max(len(a),len(b)))])
def pneg(a):return [neg(x)for x in a]
def pscale(a,b):return trim([mul(x,b)for x in a])
def pmul(a,b):
 r=[Z]*(len(a)+len(b)-1) if a and b else []
 for i,x in enumerate(a):
  for j,y in enumerate(b):r[i+j]=add(r[i+j],mul(x,y))
 return trim(r)
def pqrem(a,b):
 a=trim(a);b=trim(b);ib=inv(b[-1]);q=[Z]*max(0,len(a)-len(b)+1)
 while len(a)>=len(b):
  n=len(a)-len(b);k=mul(ib,a[-1]);q[n]=k;a=padd(a,pneg([Z]*n+pscale(b,k)))
 return trim(q),a
def pgcd(a,b):
 while b:q,r=pqrem(a,b);a,b=b,r
 return pscale(a,inv(a[-1]))
def pval(a,t):
 o=Z
 for a0 in reversed(a):o=add(mul(o,t),a0)
 return o
def divexact(a,b):
 q,r=pqrem(a,b);assert not r;return q
rem,p5,hh,mat=nx.next13();H=trim(rem[0][:7]);G=trim(rem[2][:7]);X=[Z,O];Y=[O,rat(-1)]
H1=pmul(X,H);H2=pmul(X,H1);G1=pmul(X,G)
def ip(f,k):return dot(f,[rat(factorial(i),factorial(i+k+1))for i in range(len(f))])
V=[H,H1,H2,G,G1];flat=[r[:11]+[rat(int(d==n))for d in range(1,9)]for n,t,r in zip(ns,T,Fh)if n<=8 and (not t or ns[t[-1]]<=5)]
bb,_=echelon(flat);flat_space=[rr[11:]for h,rr in sorted(bb.items())if h>=11];assert len(flat_space)==5
assert len(echelon([vv+[Z]*(8-len(vv)) for vv in V]+flat_space)[0])==5
c1=mul(ip(G,4),inv(ip(H1,4)));a2=mul(ip(G,3),inv(ip(H2,3)));b2=mul(ip(G1,3),inv(ip(H2,3)));assert add(b2,neg(c1))==a2 and a2!=Z
N=padd(G,pneg(pscale(H1,c1)));D=H;g=pgcd(N,D);D=divexact(D,g);N=divexact(N,g);C=mul(pval(N,O),inv(pval(D,O)))
Ud=pscale(pmul(Y,D),a2);Un=padd(Ud,padd(N,pneg(pscale(D,C))));g=pgcd(Un,Ud);Un=divexact(Un,g);Ud=divexact(Ud,g)
def comp(F,n):
 r=[O];out=[];d=[O]
 for i in range(n+1):
  l=[O]
  for _ in range(n-i):l=pmul(l,Ud)
  if i<len(F):out=padd(out,pscale(pmul(r,l),F[i]))
  r=pmul(r,Un)
 return out
n=max(len(N),len(D))-1
elim=padd(pmul(comp(N,n),D),pneg(pmul(comp(D,n),N)))
for spot in [padd(Un,pneg(pmul(Ud,X))),D,Ud,H,Y,X]:
 g=pgcd(elim,spot);elim=divexact(elim,g)
elim=pscale(elim,inv(elim[-1]))
def num(a):
 import mpmath as m
 m.mp.dps=90;r=m.sqrt(3);s=m.sqrt(7);t=m.sqrt(147+42*s);h=[1,r,s,r*s,t,t*r,t*s,t*r*s];return sum(u*v for u,v in zip(h,a[0]))/a[1]
print('flat size8 alias space = span(H,xH,x²H,G,xG), dimension five; third clock forced to one.')
print('reduced eliminant degree',len(elim)-1,'U-num/den degrees',len(Un)-1,len(Ud)-1,flush=True)
if __name__=='__main__':
 import sympy as sy
 x=sy.symbols('x');p=sum(sy.Float(str(num(a)),70)*x**i for i,a in enumerate(elim));roots=sy.nroots(p,60,300)
 for z in roots:
  if abs(sy.im(z))<1e-20:
   a=F(str(float(sy.re(z))));u=num(pval(Un,rat(a.numerator,a.denominator)))/num(pval(Ud,rat(a.numerator,a.denominator)))
   print('principal t,u',str(z)[:20],str(u)[:20],flush=True)
