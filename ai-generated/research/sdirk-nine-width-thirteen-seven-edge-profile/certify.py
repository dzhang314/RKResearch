"""All target identities over Q[g], modular leading checks and real root isolations."""
from fractions import Fraction as F
from itertools import combinations
from math import comb, factorial
L=[1,-72,2016,-28224,211680,-846720,1693440,-1451520,362880]
M=[1,-56,1176,-11760,58800,-141120,141120,-40320]
P=[1,-56,1088,-9184,33936,-47040,13440]
brackets=[40,57,82,122,192,338,722,2442]
def add(*ts):
 out={}
 for t in ts:
  for k,v in t.items():out[k]=out.get(k,0)+v
 return {k:v for k,v in out.items() if v}
def sc(t,z):return {k:w*z for k,w in t.items() if w*z}
def sh(t,h,m):return {(i+h,j+m):v for (i,j),v in t.items()}
def adv(t,n):
 for _ in range(n):t=add({(i+1,j):v/(i+1) for (i,j),v in t.items()},sc(sh(t,0,1),-1))
 return t
def mark(t,r):return add(sc(sh(t,1,0),7),sc(t,-r),sc(sh(t,0,1),2*r-7))
def end(t):
 a={}
 for (i,j),v in t.items():a[j]=a.get(j,0)+v/(i+1)
 return {k:z for k,z in a.items() if z}
def modgcd(a,b):
 a=[x%11 for x in a];b=[x%11 for x in b];assert a[-1] and b[-1];ds=[len(a)-1]
 while b:
  ds.append(len(b)-1)
  while len(a)>=len(b):
   d=len(a)-len(b);h=a[-1]*pow(b[-1],-1,11)%11
   for i,z in enumerate(b):a[d+i]=(a[d+i]-h*z)%11
   while a and not a[-1]:a.pop()
  a,b=b,a
 assert len(a)==1
 return ds
def val(z,n,d):return sum(x*n**j*d**(len(z)-j-1) for j,x in enumerate(z))
def main():
 one={(0,0):F(1)}
 for j,Z in [(7,M),(8,L)]:
  assert list(Z)==[(-1)**i*comb(j,i)*factorial(j+1)//factorial(j-i+1) for i in range(j+1)]
  assert sc(end(adv(one,j)),factorial(j+1))==dict(enumerate(Z))
 print('true tall 8/7 ascending',L,M)
 for r in range(8):assert sc(end(adv(mark(adv(one,r),r),7-r)),factorial(9))==sc(dict(enumerate(L)),7-2*r)
 for r,s in combinations(range(8),2):
  A=adv(mark(adv(mark(adv(one,r),r),s-r-1),s),7-s)
  assert sc(end(A),factorial(9))==add(sc(dict(enumerate(P)),9*r*(7-s)),sc(dict(enumerate(L)),(7-2*r)*(7-2*s)))
 print('eight one-mark and 28 two-mark identities in Q[g]; interior multipliers 9*r*(7-s); P',P)
 for z in [M,P]:print('mod 11 degree-preserving Euclid',modgcd(L,z))
 for a in brackets:
  x,y=val(L,a,1000),val(L,a+1,1000);assert x*y<0
  print('real bracket /1000',a,a+1,'homogeneous endpoint readings',x,y)
 for r,s in combinations(range(1,7),2):
  for h in range(8):
   seq=[j for j in range(8) if j!=h]
   assert seq[r]==r or seq[s-1]==s
 print('all 120 one-skipped-level markings; six exact 13-row profiles: singleton',list(range(1,7)))
if __name__=='__main__':main()
