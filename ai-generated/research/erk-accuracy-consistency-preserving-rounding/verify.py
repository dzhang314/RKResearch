"""Brute-force exact independent validation of carry optimization."""
from balanced import *
from itertools import product
import random
class D:
 kind='rational'
rng=random.Random(20261206)
def brute(opt,e):
    a=[]
    for b in product(*(d['choices']for d in opt)):
        if sum(b)!=1:continue
        costs=max(d['cost'][d['choices'].index(x)][e]for x,d in zip(b,opt))
        flips=sum(x!=d['nearest']for x,d in zip(b,opt))
        a.append((costs,flips))
    return min(a)if a else None
for n in range(2,10):
    for k in range(20):
        A=[Q(rng.randrange(-15,16),rng.randrange(1,23))for _ in range(n-1)]
        A.append(1-sum(A))
        q=rng.randrange(3,9);O=[bracket(D(),x,q)for x in A]
        z=balance(O);v=brute(O,1)
        assert z['feasible']==(v is not None)
        if v is not None:assert (Q(z['minimaxCostBounds'][1]),z['flips'])==v
for q in (4,11,24,53):
    M=Q(3)*Q(2)**(q-1);b=(M+Q(1,2),-M+Q(1,2));assert sum(b)==1
    O=[bracket(D(),x,q)for x in b];z=balance(O)
    assert z['certifiedInfeasible'] and brute(O,1)is None
print('160 independent exhaustive signed-weight fixtures and four exact same-binade infeasibility cases passed.')
for n in range(2,7):
    for k in range(10):
        A=[Q(rng.randrange(-10,11),rng.randrange(1,18))for _ in range(n-1)];A.append(1-sum(A));q=5
        B=[bracket(D(),x,q)for x in A];O=[neighbors(d,q,Q(3))for d in B]
        v=brute(O,1);g0=general_optimize(O,1,Q(3))
        # O includes exact rational costs at most3; exhaustive truth.
        assert (v is None)==(g0 is None)
        if v is not None:assert v==(g0[0],g0[1][0])
print('50 further exhaustive multi-choice dyadic carry fixtures passed.')
# Positive weights can also be too disparate for any small-relative repair.
# If y2>0 and y1+y2=1, q-bit y1<1 forces y2>=2^-q.
for q in (11,24,53):
    eps=Q(2)**(-3*q);u=Q(2)**(-q)
    O=[bracket(D(),x,q)for x in (1-eps,eps)]
    assert u>eps*(1+64*u)
    z=multineighbor(O,q)
    assert not z['feasible']and z['certifiedNoSolutionWithinRadius']
# Closed-form q-bit RK4 consistency repair, including exact order two and
# the global minimax lower bound from the first non-nearest neighbor.
for q in range(4,114):
    u=Q(2)**(-q);t=rn(Q(1,6),q);e=t-Q(1,6);assert abs(e)==u/12
    b=(t,2*t,1-4*t,t)
    assert sum(b)==1 and all(rn(v,q)==v for v in b)
    assert b[1]/2+b[2]/2+b[3]==Q(1,2)
    assert b[1]/4+b[2]/4+b[3]-Q(1,3)==e/2
    assert b[2]/4+b[3]/2-Q(1,6)==-e/2
    O=[bracket(D(),x,q)for x in (Q(1,6),Q(1,3),Q(1,3),Q(1,6))]
    z=multineighbor(O,q);assert z['feasible']and z['minimaxCostBounds']==['1','1']and z['flips']==1
print('Positive tiny-weight impossibility and RK4 closed-form global minima at all 110 precisions passed.')
