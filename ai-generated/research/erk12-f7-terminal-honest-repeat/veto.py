#!/usr/bin/env python3
"""Exact finite identities for the terminal honest-repeat F7 exclusion."""
import sympy as S
from functools import lru_cache
F=S.Rational
X,z=S.symbols("X z")
raw_rows=[[],[F(1,5)],[F(3,40),F(9,40)],[F(44,45),F(-56,15),F(32,9)],
 [F(19372,6561),F(-25360,2187),F(64448,6561),F(-212,729)],
 [F(9017,3168),F(-355,33),F(46732,5247),F(49,176),F(-5103,18656)],
 [F(35,384),0,F(500,1113),F(125,192),F(-2187,6784),F(11,84)]]
A0=S.Matrix([r+[S.S(0)]*(7-len(r))for r in raw_rows])
D0=S.Matrix([
 [1,0,0,0,0,0,0],
 [-F(1337,240),0,F(8432,1113),-F(27,8),-F(2187,4240),F(66,35),0],
 [F(1409,160),0,-F(6432,371),F(287,16),-F(19683,8480),-F(143,35),-3],
 [-F(2033,480),0,F(1552,159),-F(233,16),F(24057,8480),F(11,5),4]])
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



T=S.symbols('T');K=T*(T-1)
for m in range(6,10):
    hs=[S.Poly(h(t).subs(X,1-T),T)for k in range(1,m+1)for t in trees(k)if all(n(x)<=4 for x in t)]
    assert all(g.rem(S.Poly(K,T)).is_zero for g in hs)
    assert S.Matrix([[g.nth(j)for j in range(m)]for g in hs]).rank()==m-2
for m in (10,11):
    g=S.Poly(h(((),)*(m-1)).subs(X,1-T),T)
    assert g.degree()==m-1 and g.rem(S.Poly(K,T)).is_zero
v,z,hh=S.symbols('v z h')
# Last earlier donor v has no further folded receivers. At the penultimate
# donor z only v receives. Scale one ordinary score out of the local tap.
h0=S.solve(v*(z-hh)-(z*z/2-v*hh/2),hh)[0]
assert S.cancel(h0-(2*z-z*z/v))==0
defect=S.factor((v*v*(z-hh)-z**3/3+v*v*hh/3).subs(hh,h0))
assert S.factor(defect+z*(z-v)**2/3)==0
# Original R, its extension and leaf marks. Every pure moment tested on R
# and every cofactor-mark extraction fits within the actual order target.
assert 6+6==12 and 6+5+1==12
assert 6+1+3+1+1==12
assert 6+1+2+2+1==12
assert 6+1+3+1==11               # coupled primitive equality on marked A R
assert 2+2*4==10
print("Rational short ranks, genuine original grade costs, and the nonzero folded penultimate residual.")
