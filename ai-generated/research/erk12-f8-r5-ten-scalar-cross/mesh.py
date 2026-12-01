from fractions import Fraction as Q
def mul(A,B):
 a=[Q(0)]*(len(A)+len(B)-1)
 for i,x in enumerate(A):
  for j,y in enumerate(B):a[i+j]+=x*y
 return a
def nd(X):
 A=[Q(1)]
 for x in X:A=mul(A,[-x,Q(1)])
 return A
def L(f):return sum(x/Q(i+1)for i,x in enumerate(f)if not i%2)
def coeff(free):
 H=mul([Q(1),Q(0),Q(-1)],nd([Q(-1,3),Q(0)]+list(free)))
 a,b,c,d=[L([Q(0)]*i+H)for i in range(4)]
 D=a*c-b*b
 if not D:return None
 b0=(-c*c+b*d)/D;b1=(b*c-a*d)/D
 return b0,b1
