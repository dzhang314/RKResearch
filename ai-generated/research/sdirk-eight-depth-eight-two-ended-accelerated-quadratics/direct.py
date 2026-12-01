"""Rooted-tree factors for the literal forward column and unnormalized signed reverse row, versus divided-power model."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from itertools import product
from functools import lru_cache
from fractions import Fraction as Q
from math import factorial
R=Path(__file__).resolve().parent;old=SourceFileLoader('literal',str(R.parent/'sdirk-eight-ten-stage-depth-seven-finite-real-diagonals/direct.py')).load_module()
def hist(g,u,v,word):
 a=lambda t:2*(3*t-2);k=lambda t:-2*(4*t-(1+2*t-t*t)*(2-t))
 front=[('NC',a(u)),('NI',-a(u)*g*(1+u)),('NN',k(u))]
 # At the original output, 1-C appears and the letter ordering reverses.
 rear=[('CN',-a(v)),('IN',a(v)*(1-g*(1+v))),('NN',k(v))]
 return sum(f*h*old.hor(old.raw((l+word+r).replace('N','A')),g) for l,f in front for r,h in rear)
def cont(g,u,v,word):
 def q(t):return [2*g*g*t*t*(t-1),-2*g*t*(2*t-1)*(t-2),(t-1)**2*(t-2)]
 a=q(u)
 for w in word:
  if w=='I':continue
  b=[0]*(len(a)+1)
  for i,h in enumerate(a):
   if w=='N':b[i]-=g*h;b[i+1]+=Q(h,i+1)
   else:b[i+1]+=h
  a=b
 b=q(v);return sum(Q(40320*h*f*factorial(i)*factorial(j),factorial(i+j+1)) for i,h in enumerate(a) for j,f in enumerate(b))
if __name__=='__main__':
 words=[''.join(z) for z in product('NCI',repeat=3)];n=0
 for g,u,v in product(range(-3,5),range(-1,3),range(-1,3)):
  for w in words:assert hist(g,u,v,w)==cont(g,u,v,w);n+=1
 print('all',n,'literal rooted-factorial versus exact Volterra checks across 27 ternary middle words; multidegree (7,3,3) proved by full tensor grid')
 # The two signed sides are related by reflecting both clocks. This also tests the sign of the unmarked coupling.
 assert all(hist(g,u,v,'NNN')==hist(g,v,u,'NNN') for g,u,v in product(range(-3,5),range(-1,3),range(-1,3)))
 print('exact interchange symmetry of the grade-seven no-mark coupling checked independently')
