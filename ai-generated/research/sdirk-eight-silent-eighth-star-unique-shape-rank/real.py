"""Independent real signed terminal determinants on all viable diagonal fibers.
All enclosures use elementary outward-rounded fixed-denominator integer arithmetic."""
from rank import *
from fractions import Fraction
from itertools import combinations
bits=384;N=1<<bits
def num(x):return Fraction(int(x.p),int(x.q)) if hasattr(x,'q') else Fraction(x)
class BI:
 def __init__(self,v,w=None):
  if w is not None:self.l,self.h=v,w
  else:
   f=num(v);self.l=f.numerator*N//f.denominator;self.h=-((-f.numerator*N)//f.denominator)
 def __add__(a,b):
  if not isinstance(b,BI):b=BI(b)
  return BI(a.l+b.l,a.h+b.h)
 __radd__=__add__
 def __neg__(a):return BI(-a.h,-a.l)
 def __sub__(a,b):return a+(-b)
 def __mul__(a,b):
  if not isinstance(b,BI):b=BI(b)
  vs=[a.l*b.l,a.l*b.h,a.h*b.l,a.h*b.h]
  return BI(min(vs)//N,-((-max(vs))//N))
 __rmul__=__mul__
 def __pow__(a,n):
  out=BI(1)
  for _ in range(n):out=out*a
  return out
 def sign(a):return 1 if a.l>0 else -1 if a.h<0 else 0
def scalar(f,x):
 a=BI(0)
 for w in reversed(f.coeffs()):a=a*x+BI(w)
 return a
def sturm(F):
 fs=[F,F.derivative()]
 while True:
  rr=-(fs[-2]%fs[-1])
  if not rr:break
  fs.append(rr)
 def var(vals):
  a=[s for s in vals if s];return sum(v!=w for v,w in zip(a,a[1:]))
 a=[(1 if p.leading_coefficient()>0 else -1) for p in fs]
 return var([e*(-1)**p.degree() for p,e in zip(fs,a)])-var(a)
def br(F,ns):
 assert sturm(F)==len(ns) and F.gcd(F.derivative()).degree()==0
 p=[int(c*F.denom()) for c in F.coeffs()]
 def eval(n,d):
  k=0;a=0
  for c in reversed(p):a=a*n+c*d**k;k+=1
  return 1 if a>0 else -1 if a<0 else 0
 sols=[]
 for i in ns:
  lo=i*N//1000;hi=-((-(i+1)*N)//1000)
  ls,hs=eval(lo,N),eval(hi,N);assert ls*hs==-1
  while hi-lo>1:
   mid=(lo+hi)//2;sg=eval(mid,N);assert sg
   if sg==ls:lo=mid
   else:hi=mid
  sols.append(BI(lo,hi))
 return sols
def populate(M,tt,uu,gg,ss):
 xp=[]
 d=[max((P.degrees()[i] for row in M for P in row),default=0) for i in (0,1,2,4)]
 for x,n in zip((tt,uu,gg,ss),d):
  ls=[BI(1)]
  for _ in range(n):ls.append(ls[-1]*x)
  xp.append(ls)
 cache={}
 def q(P):
  res=[BI(0) for _ in range(P.degrees()[3]+1)]
  for (i,j,k,r,l),a in P.to_dict().items():
   ix=i,j,k,l
   if ix not in cache:cache[ix]=xp[0][i]*xp[1][j]*xp[2][k]*xp[3][l]
   res[r]=res[r]+BI(a)*cache[ix]
  return res
 return [[q(P) for P in row] for row in M]
def conv(A,B):
 o=[BI(0)]*(len(A)+len(B)-1)
 for i,a in enumerate(A):
  for j,b in enumerate(B):o[i+j]=o[i+j]+a*b
 return o
def pm(A,B,sg=1):
 out=[]
 for i in range(max(len(A),len(B))):out.append((A[i] if i<len(A) else BI(0))+sg*(B[i] if i<len(B) else BI(0)))
 return out
def mm(A,B,H):
 z=[]
 for i in range(3):z=pm(z,conv(A[i],pm(conv(B[(i+1)%3],H[(i+2)%3]),conv(B[(i+2)%3],H[(i+1)%3]),-1)))
 return z
def rd(B,C):
 n,m=len(B)-1,len(C)-1
 mat=[[None]*i+B[::-1]+[None]*(m-i-1) for i in range(m)]+[[None]*i+C[::-1]+[None]*(n-i-1) for i in range(n)]
 d={0:BI(1)}
 for rr in mat:
  nx={}
  for k,ss in d.items():
   for j,v in enumerate(rr):
    if v is None or k&(1<<j):continue
    a=k|1<<j;sg=(-1)**(k>>(j+1)).bit_count();nx[a]=nx.get(a,BI(0))+sg*(ss*v)
  d=nx
 return d[(1<<(m+n))-1]
ts=br(fmpq_poly([-1,0,2]),[-708,707]);us=br(fmpq_poly([2,-1,-4,1]),[-762,636,4124])
se=[(146,165,197,2335),(-268,2,25,39,66,104,169,220,306,854,1511,2254)]

if __name__=='__main__':
 M=cal()[0];d=rankzero()
 total=0
 for j,(F,sf) in enumerate(d):
  gl=br(F,se[j]);print('G12_'+str(j),'Sturm real-root count',sturm(F),'disjoint certified thousandth starts',se[j])
  if j==1:
   assert not red(at(cal()[2][2],4,lft(sf))%lft(F))
   print('  all twelve violate exact H4(s)=0; never inferred from a small numerical amplitude')
   continue
  signs=[]
  for ii,gr in enumerate(gl):
   sr=scalar(sf,gr);ssigns=[]
   for tr in ts:
    for ur in us:
     v=populate(M[:4],tr,ur,gr,sr)
     h=rd(mm(v[0],v[1],v[2]),mm(v[0],v[1],v[3]))
     assert h.sign() and h.l<=h.h
     ssigns.append(h.sign());total+=1
   signs.append(ssigns)
  print('  full true cubic/quartic terminal Sylvester interval signs, t increasing then u increasing:',signs)
 assert total==24
 print('strict intervals 24/24, dyadic bits',bits)
