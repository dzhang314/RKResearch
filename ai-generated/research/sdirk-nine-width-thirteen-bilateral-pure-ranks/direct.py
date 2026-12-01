"""Independent direct physical rows, reflected beta integral, symbolic-grid proof."""
from fractions import Fraction as F
from itertools import permutations
from math import factorial
def mv(A,v):return [sum(x*y for x,y in zip(r,v))for r in A]
def cp(a,b):return [x*y for x,y in zip(a,b)]
def minus(a,b):return [x-y for x,y in zip(a,b)]
def sm(a,k):return [k*x for x in a]
def physical(g,t):
 # Before the first departure all strict sums vanish even with nonzero cancelling taps.
 # The fourth has freely split (but fixed-sum t) input, the fifth truly differs.
 A=[[g,0,0,0,0],[0,g,0,0,0],[11,-11,g,0,0],[4,t+3,-7,g,0],[3,-1,0,6,g]]
 C=mv(A,[1]*5);assert C[:4]==[g,g,g,g+t]
 Ac=mv(A,C);Ac2=mv(A,cp(C,C));A2c=mv(A,Ac);Dd=minus(sm(Ac,2),cp(C,C));Ndd=minus(mv(A,Dd),sm(Dd,g));beta=g*g+2*g*t-t*t
 aa=minus(sm(cp(minus(C,[g]*5),Dd),g*g),sm(Ndd,beta));bb=minus(minus(sm(Ac2,2),A2c),cp(C,Ac))
 assert not any(aa[:4]+bb[:4]);assert Dd[0]==g*g and Ndd[0]==0 and Ndd[3]==g*g*t
 # A literal sink has independent physical clock and nonzero or zero arbitrary weight.
 v=[3,-2,0,11,7];Y=lambda z:cp(minus([1]*5,C),z);U=lambda z:mv(list(zip(*A)),z)
 Rb=minus(minus(Y(U(v)),U(Y(v))),U(U(v)));xi=minus(U(v),Y(v))
 assert Rb[-1]==-g*g*v[-1] and xi[-1]==(g-1+C[-1])*v[-1]
def detbeta(n):
 a=[[F(factorial(i)*factorial(j),factorial(i+j+1))for j in range(n)]for i in range(n)]
 d=F()
 for p in permutations(range(n)):
  v=(-1)**sum(x>y for i,x in enumerate(p)for y in p[i+1:])
  for i,j in enumerate(p):v*=a[i][j]
  d+=v
 return d
def main():
 for i in range(1,6):
  d=detbeta(i);assert d;print('direct beta-integral determinant',i,d)
 for g in range(-3,4):
  for t in range(-3,4):physical(g,t)
 print('49 original physical matrix pairs: all first-four pivot, true tap, arbitrary sink checks; coordinate polynomial degree at most five in each parameter')
 for t in range(2,14):
  for s in range(2,14):
   if 8+t+s<=13:
    assert (t==2 and s in (2,3))or(t==3 and s==2);print('permitted dimensions',t,s,'minimum pure weight-kernel',max(0,2*t-5))
if __name__=='__main__':main()
