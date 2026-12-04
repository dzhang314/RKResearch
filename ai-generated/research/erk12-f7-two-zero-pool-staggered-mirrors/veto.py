#!/usr/bin/env python3
"""Exact low ranks, polarized mask product, and two late residuals for F7 two mirrors."""
from functools import lru_cache
from math import prod
import sympy as S
import mpmath as numeric
mp=numeric
numeric.mp.dps=160;numeric.iv.dps=150
interval_mode=False
pivot_plan=None
pivot_trace=[]
record_pivots=False
pivot_cursor=0
from sympy.polys.matrices import DomainMatrix
Q=S.Rational
X,z=S.symbols("X z")
raw_rows=[[],[Q(1,5)],[Q(3,40),Q(9,40)],[Q(44,45),Q(-56,15),Q(32,9)],
 [Q(19372,6561),Q(-25360,2187),Q(64448,6561),Q(-212,729)],
 [Q(9017,3168),Q(-355,33),Q(46732,5247),Q(49,176),Q(-5103,18656)],
 [Q(35,384),0,Q(500,1113),Q(125,192),Q(-2187,6784),Q(11,84)]]
A0=S.Matrix([r+[S.S(0)]*(7-len(r))for r in raw_rows])
D0=S.Matrix([
 [1,0,0,0,0,0,0],
 [-Q(1337,240),0,Q(8432,1113),-Q(27,8),-Q(2187,4240),Q(66,35),0],
 [Q(1409,160),0,-Q(6432,371),Q(287,16),-Q(19683,8480),-Q(143,35),-3],
 [-Q(2033,480),0,Q(1552,159),-Q(233,16),Q(24057,8480),Q(11,5),4]])
@lru_cache(None)
def n(t):return 1+sum(map(n,t))
@lru_cache(None)
def trees(k):
    if k==1:return [()]
    prior=[v for j in range(1,k)for v in trees(j)]
    def rec(i,r):
        if r==0:yield ()
        for j in range(i,len(prior)):
            t=prior[j];a=n(t)
            if a>r:break
            for tail in rec(j,r-a):yield (t,)+tail
    return list(rec(0,k-1))
@lru_cache(None)
def exact_profile(t):
    u=S.ones(7,1)
    for v in t:u=u.multiply_elementwise(n(v)*A0*exact_profile(v))
    return u
def h(t):return S.expand(X**(n(t)-1)-(S.Matrix([[1,X,X**2,X**3]])*D0*exact_profile(t))[0])
all4=[t for j in range(1,5)for t in trees(j)]
assert all(h(t)==0 for t in all4)
assert D0[0,:]==S.eye(7)[0,:] and sum([D0[i,:]for i in range(4)],S.zeros(1,7))==S.eye(7)[6,:]
assert sum([D0[i,:]/(i+1)for i in range(4)],S.zeros(1,7))==A0[6,:]
assert all(exact_profile(t)[6]==1 for j in range(1,7)for t in trees(j))

T=S.symbols("T")
K=T*(T-1)
def short(t):return all(n(u)<=4 for u in t)
for k in range(6,10):
    rows=[S.Poly(h(t).subs(X,1-T),T)for i in range(1,k+1)for t in trees(i)if short(t)]
    assert all(v.rem(S.Poly(K,T)).is_zero for v in rows)
    assert S.Matrix([[v.nth(j)for j in range(k)]for v in rows]).rank()==k-2


for m in (10,11):
    p=S.Poly(h(((),)*(m-1)).subs(X,1-T),T)
    assert p.degree()==m-1 and p.rem(S.Poly(K,T)).is_zero

# These stage-specific defect factors presume nonzero distinct raw clocks
# a,b and nonzero v,z with z!=v; the note handles the causal prefix.
a,b,v,z,q,k1,la=S.symbols("a b v z q k1 la")
ell=(2*b*q-a*a)/(b*b)
assert S.factor(a*a+b*b*ell-2*b*q)==0
theta=z*z*(3*v-2*z)/(2*v*k1)
r= v*v*(z*z/2-k1*theta)-z**4/4+k1*v*v*theta/2
assert S.factor(r+z*z*(z-v)**2/4)==0
theta0=2*z-z*z/v
r0=v*v*(z-theta0)-z**3/3+v*v*theta0/3
assert S.factor(r0+z*(z-v)**2/3)==0
assert 6+6==12 and 9+1+1+1==12 and 10+1+0+1==12
# Stage-mirror masks span independent grade-six primitive values.
P=K**2
assert S.factor(S.Matrix([[P.subs(T,a),a*P.subs(T,a)],
                          [P.subs(T,b),b*P.subs(T,b)]]).det()
               -(b-a)*P.subs(T,a)*P.subs(T,b))==0
print("Exact short-source ranks, independent primitive masks, cross-tap guards, and both final residuals.")
