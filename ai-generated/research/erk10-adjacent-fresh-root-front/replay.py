#!/usr/bin/env python3
"""Independent exact fresh-root obstruction; python-flint 0.9 (only Q used)."""
from flint import fmpq_mpoly_ctx, fmpq_poly
from itertools import permutations
from functools import reduce
from operator import mul
from math import factorial

R=fmpq_mpoly_ctx.get(('t','s','a'), ordering='lex')
t,s,a=R.gens()
L=lambda x:42*x**4-84*x**3+56*x**2-14*x+1
co=[1,-14,56,-84,42]
def prod(xs):return reduce(mul,xs,1)
m=[factorial(j+1)*t**j*prod(h-s for h in range(j+2,6)) for j in range(5)]
phi=sum(b*v for b,v in zip(co,m))
def red(v):return divmod(divmod(v,phi)[1],L(a))[1]
def num(mm):return sum(co[k]*sum(mm[j]*a**(k-1-j)for j in range(k))for k in range(1,5))
P=num(m)
M=[[m[j],m[j+1],a**(j+1)/(j+2),sum(m[h]*a**(j-h)for h in range(j+1))/(j+2)] for j in range(4)]
delta=red(sum((-1)**sum(c>d for i,c in enumerate(q) for d in q[i+1:])*
              prod(M[i][j]for i,j in enumerate(q)) for q in permutations(range(4))))
def univ(v,j):
    terms=v.to_dict()
    return fmpq_poly([terms.get(tuple(k if i==j else 0 for i in range(3)),0)for k in range(v.degrees()[j]+1)])
def norm(p):
    q=divmod(phi.resultant(p,0),L(a))[1]
    return univ(L(a).resultant(q,2),1)
U=fmpq_poly([0,1])
g=norm(P).gcd(norm(delta))
expect=U**12*(U-2)**4*(U-3)**8*(U-4)**12*(U-5)**16
assert g==expect
print("monic gcd of the two degree-preserving norm restrictions:",g.factor())
for k in [2,3,4,5]:
    f0=univ(phi.subs({'s':k}),0)
    p0=univ(L(a).resultant(P.subs({'s':k}),2),0)
    d0=univ(L(a).resultant(delta.subs({'s':k}),2),0)
    q=f0.gcd(p0).gcd(d0)
    assert q==U**(k-1)
    print("s =",k,"=> t-gcd =",q)
for k in range(1,5):
    mm=[-co[k],0,0,0,0]
    mm[k]=1
    p0=univ(num(mm),2)
    assert p0.gcd(univ(L(a),2))==1
    print("t=0, s =",k+1,": missing-pole numerator",p0,", gcd with L = 1")
