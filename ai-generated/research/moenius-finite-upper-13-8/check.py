from math import isqrt
def c(n,w,a):
 m=(n-1+w)//a
 return a*w+w*(w-1)//2+(2*a+w-1)*(m//2)+a*(m%2)
def cost(n,k,B,a):
 W=n-k-1
 w,r=divmod(W,B)
 if B>W or B*(2*a-1)+W>2*n:return 10**12
 return n+(B-r)*c(n,w,a)+(r*c(n,w+1,a) if r else 0)
D=[0,1]
for n in range(2,401):
 W=(n-1)//2
 # min-plus sums of separately optimized block costs, retain site count.
 single=[(0,0)]+[min((c(n,w,a),2*a+w-1) for a in range(1,isqrt(n)+4)) for w in range(1,W+1)]
 best=D[n-1]+n
 prev=[(0,0)]+[(10**12,0)]*W
 for B in range(1,7):
  nxt=[(10**12,0)]*(W+1)
  for w in range(B,W+1):
   nxt[w]=min((prev[w-j][0]+single[j][0],prev[w-j][1]+single[j][1]) for j in range(1,w-B+2))
   k=n-w-1
   if k>=1 and n<=2*k+2 and nxt[w][1]<=2*n:best=min(best,D[k]+n+nxt[w][0])
  prev=nxt
 D.append(best)
for n in range(401,30001):
 best=D[n-1]+n
 a=max(1,isqrt(n//2))
 for B in range(1,13):
  w0=isqrt(2*n)
  for W in [B*w0*fac//10 for fac in (7,8,9,10,11,12,13)]:
   k=n-W-1
   if k>=1 and n<=2*k+2:
    best=min(best,D[k]+cost(n,k,B,a))
 D.append(best)
# Exact finite inequality, not a floating-point test.
from fractions import Fraction as F
def count(p):
 return min(1+p*(p-1)//2,p+D[p//2]+D[p-p//2-1])
assert all(64*count(p)**2<=169*p**3 for p in range(1,60001))
worst=max(range(1,60001),key=lambda p:F(count(p)**2,p**3))
def U(m):return F(190,3)*m**3+65*m*m+F(5,3)*m
assert D[10*54**2]<=U(54)
# For t=sqrt(p/20)>=54, m=ceil(t)<=55*t/54.
# Divide p+2U(m) by t^3 and bound every inverse t.
r=F(55,54)
C=F(380,3)*r**3+(20+130*r**2)/54+F(10,3)*r/54**2
assert C*C < F(169,64)*20**3
print("Finite worst:",worst,count(worst),count(worst)/worst**1.5)
print("Base:",D[10*54**2],U(54),"tail squared:",C*C)
