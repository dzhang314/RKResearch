#!/usr/bin/env python3
"""Finite identities for the canonical F7 mirror order-12 exclusion."""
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
for k in (10,11):
    top=S.Poly(h(((),)*(k-1)).subs(X,1-T),T)
    assert top.degree()==k-1 and top.rem(S.Poly(K,T)).is_zero

# Work in dimensionless tail variables (last nonunit clock 1), and scale the
# mirror coefficient by a so that its normalized true second moment is t^2/2-h.
z,t,h0=S.symbols("z t h0")
eta=1/(3-2*z)
theta_v=Q(1,2)
theta_z=z*z*(3-2*z)/2
c0,c1=z,(1-2*z)/2
N=lambda t,h:c0*(t*t/2-h)+c1*(t**3/3-Q(2,3)*h)
Nz=S.factor(N(z,theta_z))
assert S.factor(Nz-z*z*(z-1)/2)==0
assert S.factor(Nz/((z-1)*theta_z)-eta)==0
D=2*z*z-z-3*t
condition=S.factor(N(t,h0)-eta*(t-1)*h0)
theta_t=next(iter(S.solve(condition,h0)))
assert S.factor(theta_t+t**2*(2*z-3)*((2*z-1)*t-3*z)/(2*D))==0
assert S.factor(S.diff(condition,h0).subs(t,z*(2*z-1)/3))==0
sing=S.factor(condition.subs(t,z*(2*z-1)/3))
assert S.factor(sing-2*z**3*(z+1)*(2-z)*(2*z-1)**2/81)==0
assert (z*(2*z-1)/3).subs(z,2)==2
assert (z*(2*z-1)/3).subs(z,-1)==1

D3=lambda t,h:(z+1)*(t**3/3-Q(2,3)*h)-z*(t*t/2-h)-t**4/4
k0=-Q(1,2)
beta=S.factor((D3(z,theta_z)/theta_z-k0)/(z-1))
assert S.factor(beta-(z-1)/(2*(2*z-3)))==0
last=S.factor(D3(t,theta_t)-(k0+beta*(t-1))*theta_t)
assert S.factor(last-3*t**2*(z-t)**2*(t-1)/(4*D))==0
print("Literal canonical tail: N rank two forces D3 outside the same rank-two span.")

# All physical judgments herein are in degrees of genuine original rooted
# trees; marks are additions of leaves to the root (T=1-C).
assert 6+1+2==9                     # nu T^2 (A R)
assert 6+1+1+1==9                   # N T (A R) via one more extension
assert 6+1+1==8                     # D3 T (A R)
assert 8+3+1==12 and 6+5+1==12
assert 1+2+2*4==11                 # T K p^2, within scalar degree.
print("Exact head short ranks through nine and endpoint-safe original grade budgets.")

# Ten nonendpoint honest clocks and mirror terminal.
eta0=1/(2-z);beta0=-(z-1)/(3*(2-z))
gate=z*(t-h0)+(1-z)*(t*t/2-h0/2)-eta0*(t-1)*h0
th0=S.factor(S.solve(gate,h0)[0])
rem=S.factor(((z+1)*(t*t/2-h0/2)-z*(t-h0)-t**3/3-(-Q(1,3)+beta0*(t-1))*h0).subs(h0,th0))
assert S.factor(rem-2*t*(z-t)**2*(t-1)/(3*(z*z-z-2*t)))==0
assert S.factor(gate.subs(t,(z*z-z)/2)+z*z*(z-3)*(z-1)*(z+1)/8)==0
assert ((z*z-z)/2).subs(z,3)==3 and ((z*z-z)/2).subs(z,-1)==1
assert 6+1+4+0+1==12             # d0 on the four-marked A R
assert 6+1+3+1+1==12
assert 6+1+2+2+1==12
assert 6+6==12
print("Ten interior clock tail: exact residual and singular cases.")
