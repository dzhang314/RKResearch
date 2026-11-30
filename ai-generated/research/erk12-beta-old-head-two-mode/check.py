"""Exact independent symbolic old rough-rank and square witness."""
from collections import defaultdict
from math import prod
import sympy as s
q=s.Rational
w=s.Symbol('w')
A=[[],[q(2,3)],[q(1,4),q(3,4)],[1,-3,4],[-1,6,-4,1],
   [w*(4*w*w-13*w+12)/12, -3*w*w*(w-2)/4, w*w*(w-1)/3,
    -w*w*(w-3)*(w-1)/12, w*w*(w-2)*(w-1)/12]]
clock=[s.expand(sum(r))for r in A]
F={}
def sz(t):return 1+sum(map(sz,t))
def at(t):
 if t not in F:
  F[t]=[s.expand(prod(sz(v)*sum(a*b for a,b in zip(row,at(v)))for v in t))for row in A]
 return F[t]
def err(t):return [s.expand(v-c**(sz(t)-1))for v,c in zip(at(t)[1:],clock[1:])]
def graft(t,i):
 if i==0:return tuple(sorted(t+((),)))
 for j,u in enumerate(t):
  if i<=sz(u):return tuple(sorted(t[:j]+(graft(u,i-1),)+t[j+1:]))
  i-=sz(u)
 raise IndexError
layer=[()]
for n in range(1,6):
 for t in layer:
  d=err(t);assert s.expand(2*d[2]+d[3])==0
 layer=sorted({graft(t,i)for t in layer for i in range(n)})
v=(((),),);u=(v,);r=((),v)
rows=[err(v),err(u),err(r),[s.expand(c*x)for c,x in zip(clock[1:],err(r))]]
assert s.factor(s.Matrix(rows)[:,[0,1,2,4]].det()-16*w*w*(w-2)**2*(w-1)/9)==0
pc=[3*sum(a*b for a,b in zip(row,at(v)))for row in A]
assert pc[3:5]==[12,0] and 2*err((v,v))[2]+err((v,v))[3]==96
print('Exact old five-rough bank: 4-dimensional through-six kernel of W, fifth released by the two-three-chain flat at size seven.')
