"""Exact literal canary for quadratic terminal banks. Standard library only."""
from fractions import Fraction as Q
from functools import lru_cache
from math import prod

def dot(a, b):
    return sum(x*y for x, y in zip(a,b,strict=True))

def mul(a,b):
    return [[dot(row,col) for col in zip(*b)] for row in a]

# Published literal: fb9ca87eaedc5275c259ac55c65592e6c7342005,
# ai-generated/research/erk-six-ring-minimum/SEVEN-STAGE-SYMBOLIC.md,
# SHA256 4ceca921137db096290cecbc07e700be19622ef7018aac00fc37629738bd2947.
ROWS = [[], [Q(1,3)], [0,Q(2,3)], [Q(1,12),Q(1,3),Q(-1,12)],
        [Q(7,4),-9,Q(9,4),6], [Q(-3,64),Q(9,8),Q(-9,64),Q(-27,64),Q(-1,64)],
        [Q(-65,4),81,Q(9,4),-33,-1,-32]]
A = [row + [0]*(7-len(row)) for row in ROWS]
b = [Q(11,120),0,Q(27,40),Q(27,40),Q(1,12),Q(-8,15),Q(1,120)]
S = [[int(i==j) for j in range(7)] for i in range(7)]
S[3][3], S[3][1] = 2, -1
Sinv = [[int(i==j) for j in range(7)] for i in range(7)]
Sinv[3][3], Sinv[3][1] = Q(1,2), Q(1,2)
Ap, bp = mul(mul(S,A),Sinv),mul([b],Sinv)[0]
tap = [-3,3,0,0,0,0,0]
none = [0]*7

def add_bank(rows, weights, reweight_origin=0):
    n = len(rows)
    bank = [row+[0]*n for row in Ap+rows]
    beta = [x+reweight_origin*int(i==0) for i,x in enumerate(bp)] + weights
    assert all(not any(row[i:]) for i,row in enumerate(bank))
    clocks = [sum(row) for row in bank]
    assert clocks[:7]==[sum(row) for row in A] and not any(clocks[7:])
    return bank,beta

bump = Q(-1,960)
new8 = [tap, [-v for v in tap]]
A9,b9 = add_bank(new8,[bump,bump], -2*bump)
A10,b10 = add_bank(new8+[none], [bump,bump,-2*bump])

def sub(t):
    yield tuple(sorted(t+((),)))
    for i,u in enumerate(t):
        for v in sub(u):
            yield tuple(sorted(t[:i]+(v,)+t[i+1:]))

trees = [None,{()}]
for n in range(2,7):
    trees.append({v for t in trees[-1] for v in sub(t)})
assert list(map(len,trees[1:])) == [1,1,2,4,9,20]

@lru_cache(None)
def tree_factor(t):
    n,k = 1,1
    for u in t:
        j,a=tree_factor(u)
        n,k=n+j,k*a
    return n,n*k

def residuals(M,w):
    @lru_cache(None)
    def v(t):
        cols = [v(u) for u in t]
        return [prod(dot(row,a) for a in cols) for row in M]
    return {t:dot(w,v(t))-Q(1,tree_factor(t)[1])
            for n in trees[1:] for t in n}

fork = (((),),((),))
marked = ((),((),),((),))
assert not any(residuals(A,b).values())
for t,d in residuals(Ap,bp).items():
    if tree_factor(t)[0]<=5:
        assert d == (Q(1,480) if t==fork else 0)
for M,w in ((A9,b9),(A10,b10)):
    for t,d in residuals(M,w).items():
        if tree_factor(t)[0]<=5: assert d==0
        if t==marked: assert d==Q(1,1440)
print("Seven-stage baseline: all 37 conditions through six.")
print("Word-equivalent change: unique size-at-most-five failure 1/480.")
print("Anchored two-row and fixed-output three-row repairs: all 17 conditions through five; marked-six defect 1/1440.")

def int0_1(p, k=0):
    return sum(x/Q(i+k+1) for i,x in enumerate(p))
nodes=(0,Q(1,3),Q(2,3),1)
D=(0,Q(-7,6),Q(9,2),-3)
def ev(p,x): return sum(a*x**i for i,a in enumerate(p))
# Independent literal read Ac for the four classical 3/8 rows.
A38=((0,0,0,0),(Q(1,3),0,0,0),(Q(-1,3),1,0,0),(1,-1,1,0))
assert tuple(sum(row) for row in A38)==nodes
assert tuple(dot(row,nodes) for row in A38)==tuple(ev(D,x) for x in nodes)
assert int0_1(D)==Q(1,6) and int0_1(D,1)==Q(49,360)
assert Q(1,24)-(int0_1(D)-int0_1(D,1))==Q(1,90)
print("Any parallel augmentation of fixed 3/8 prefix fails the order-four first-Beta prefix identity by 1/90.")
