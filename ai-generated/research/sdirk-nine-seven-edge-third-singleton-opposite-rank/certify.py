"""Original rational rooted-word moments; no field of numerical diagonal roots is selected."""
from fractions import Fraction as F
from math import factorial
def add(f,g):return [a+b for a,b in zip(f+[F(0)]*max(0,len(g)-len(f)),g+[F(0)]*max(0,len(f)-len(g)))]
def scale(a,f):return [F(a)*v for v in f]
def N(f):return add([F(0)]+[v/F(i+1)for i,v in enumerate(f)],scale(-1,f))
def H(f):return add([F(0)]+f,scale(-1,f))
def word(w,f):
 for op in w[::-1]:f={'N':N,'H':H}[op](f)
 return f
def average(f):return [v/F(i+1)for i,v in enumerate(f)]
def trim(f):
 f=f[:]
 while f and not f[-1]:f.pop()
 return f
def proofs():
 lam=average(word('N'*7,[F(1)]));l8=average(word('N'*8,[F(1)]));cs=[]
 for j in (2,3,4,5):
  mu=average(word('N'*(7-j)+'H'+'N'*j,[F(1)]));tlam=add([F(0)]+lam,scale(-2,lam));res=add(scale(7,mu),scale(-j,tlam));c=res[-1]/l8[-1];assert not trim(add(res,scale(-c,l8)));v=[[int(7*factorial(10)*x)for x in mu],[int(j*factorial(10)*x)for x in tlam],[int(c*factorial(10)*x)for x in l8]];assert all(a==b+d for a,b,d in zip(*v));cs.append((j,c,v))
 for deg in range(11):
  f=[F(0)]*deg+[F(1)];a=word('NNHNN',f);b=word('NHNNN',f);c=word('HNNNN',f);assert not trim(add(add(a,scale(-2,b)),c))
 print('7*marked−j*(T−2)*lambda7 as multiples of original lambda8',[(j,int(c))for j,c,_ in cs],'and formal four-hop commutator annihilates the scalar model')
 return cs
if __name__=='__main__':proofs()
