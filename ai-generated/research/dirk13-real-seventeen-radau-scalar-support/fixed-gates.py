from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'dirk13-real-seventeen-fixed-quadratic-support'))
from fixed import *
def gcd(a,b):
 a=[x%p for x in a]; b=[x%p for x in b]
 while a and not a[-1]:a.pop()
 while b and not b[-1]:b.pop()
 while b:
  while len(a)>=len(b):
   k=len(a)-len(b);q=a[-1]*iv(b[-1])%p
   for j,w in enumerate(b):a[k+j]=(a[k+j]-q*w)%p
   while a and not a[-1]:a.pop()
  a,b=b,a
 return a
for s,z,x in permutations(X,3):
 t,u=z*iv(s)%p,x*iv(s)%p
 assert (3*t-1)*(t-3)*(u*(t*t-6*t+1)+2*t*(t+1))%p
 B=[56*t-15,40*t-10,25];C=[12*t-5,20*t-10,15]
 D=add(sc(B,4*u),sc(mul([-1,1],C),5))
 M=[32*t*t+80*t-25,2240*t*t-2800*t+500,800*t*t+1520*t-550,1200*t-300,375]
 assert len(gcd(M,D))==1
print('p=40849: all 210 ordered scalar triples pass free-third no-go and exceptional free-fourth univariate gcd.')
