"""Independent polynomial quotient from a spanning primitive power basis.

Construct candidate primitive multiplication matrix, change basis exactly,
then check every multiplication-table entry in the monic univariate quotient.
The resulting verifier uses FLINT polynomial arithmetic and independently
enumerated rooted trees.
"""
from mixed import mixed_load
from feagin import Q,G,fmpq,fmpq_mat
from flint import fmpq_poly, fmpz_poly
from functools import cache
def quotient(data):
 ring,T=mixed_load(data);d=ring.d
 def F(x):return fmpq(str(Q(x)))
 # Use a relatively small primitive element including the scaled cubic or
 # quadratic generator. All powers must span, checked by exact inversion.
 E=None
 for j in range(1,5):
  u=ring.sum(ring.scale(v,j**i)for i,v in enumerate(ring.generators.values()))
  p=[ring.one]
  for k in range(d):p.append(ring.mul(p[-1],u))
  M=fmpq_mat([[F(x)for x in row]for row in zip(*p[:-1])])
  try:N=M.inv()
  except ZeroDivisionError:continue
  except ValueError:continue
  E=p,N,u;break
 assert E is not None,'no spanning primitive element found'
 p,N,u=E
 v=N*fmpq_mat([[F(x)]for x in p[-1]])
 m=fmpq_poly([-v[i,0]for i in range(d)]+[1])
 one=fmpq_poly([1]);zero=fmpq_poly([])
 basis=[fmpq_poly([N[i,j]for i in range(d)])for j in range(d)]
 def mul(a,b):return a*b % m
 def prod(V):
  r=one
  for v in V:r=mul(r,v)
  return r
 def conv(a):
  z=zero
  for c,p in zip(a,basis):
   q=F(c)
   if q:z+=q*p
  return z
 assert conv(u)==fmpq_poly([0,1]) and basis[0]==one
 for i in range(d):
  for j in range(d):
   a=zero
   for k,b in ring.mult[i][j]:a+=F(b)*basis[k]
   assert mul(basis[i],basis[j])==a,(i,j)
 A,b=T
 return m,conv,mul,prod,tuple(tuple(conv(a)for a in row)for row in A),tuple(map(conv,b)),one,zero
