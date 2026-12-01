"""Independent exact Gaussian arithmetic on formal centered ±a,±b and a full split prime; standard library only."""
from fractions import Fraction as F
from functools import reduce
from operator import mul
from itertools import permutations
# a and b are centered on [-1,1]: rho^2=30, a^2=(15+2rho)/35, b^2=(15-2rho)/35.
# An entry is indexed by rho^i a^j b^k, 0<=i,j,k<2.
def val(k=0):return {(0,0,0):F(k)} if k else {}
def add(a,b):
 d=a.copy()
 for k,v in b.items():d[k]=d.get(k,0)+v
 return {k:v for k,v in d.items() if v}
def sc(a,h):return {k:h*v for k,v in a.items() if h*v}
def sub(a,b):return add(a,sc(b,-1))
def fold(i,j,k,v):
 if j>1:return add(fold(i,j-2,k,v*F(3,7)),fold(i+1,j-2,k,v*F(2,35)))
 if k>1:return add(fold(i,j,k-2,v*F(3,7)),fold(i+1,j,k-2,v*F(-2,35)))
 return {(i%2,j,k):30**(i//2)*v}
def mult(a,b):
 z={}
 for (i,j,k),v in a.items():
  for (l,m,n),w in b.items():z=add(z,fold(i+l,j+m,k+n,v*w))
 return z
def power(a,n):return reduce(mult,[a]*n,val(1))
def fp(cs,x):
 z={}
 for h in reversed(cs):z=add(mult(z,x),val(h))
 return z
cs=[1,-20,90,-140,70]
a,b={(0,1,0):F(1)},{(0,0,1):F(1)}
nodes=[sc(add(val(1),q),F(1,2)) for q in (a,sc(a,-1),b,sc(b,-1))]
assert all(not fp(cs,z) for z in nodes)
# Test units, not just a nonzero formal tuple: over the possibly split quadratic tower check the full rational determinant of multiplication.
basis=[{(i,j,k):F(1)} for i in range(2) for j in range(2) for k in range(2)];bk=[next(iter(w)) for w in basis]
def unit(a):
 m=[[mult(a,w).get(k,F(0)) for w in basis] for k in bk]
 for i in range(8):
  j=next(j for j in range(i,8) if m[j][i]);m[i],m[j]=m[j],m[i];p=m[i][i]
  for j in range(i+1,8):
   r=m[j][i]/p;m[j]=[s-r*t for s,t in zip(m[j],m[i])]
for g,x in permutations(nodes,2):
 h=sub(x,g)
 unit(fp(cs,sub(sc(g,4),x)));unit(fp(cs,sub(sc(x,2),g)))
 unit(sub(add(add(sc(power(h,3),-1),sc(mult(g,power(h,2)),4)),mult(power(g,2),h)),sc(power(g,3),2)))
print('rational centered triple-quadratic algebra: 36 multiplication-unit matrices on the 12 ordered pairs')
p=103;f=lambda x:sum(v*x**j for j,v in enumerate(cs))%p;A=[j for j in range(p) if f(j)==0];assert A==[7,30,74,97] and cs[-1]%p
for g,x in permutations(A,2):
 assert (4*g-x)%p not in A and (2*x-g)%p not in A
 w=(x-g)*pow(g,-1,p)%p;assert (-w**3+4*w*w+w-2)%p
print('split 103: all four roots 7,30,74,97; all 12 oriented neighbor choices exclude double/progression/silent-feed')
