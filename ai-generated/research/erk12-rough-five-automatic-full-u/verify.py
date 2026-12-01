"""Independent exact rooted-template and positivity replay for the F7 rank lift."""
from fractions import Fraction as Q
from math import prod
from functools import lru_cache

leaf=()
@lru_cache(None)
def size(t):
    return 1+sum(map(size,t))
@lru_cache(None)
def gamma(t):
    return size(t)*prod(map(gamma,t))
def add_leaf(t):
    return tuple(sorted(t+(leaf,)))
def graft(t):
    yield add_leaf(t)
    for i,b in enumerate(t):
        for q in graft(b):
            yield tuple(sorted(t[:i]+(q,)+t[i+1:]))
levels=[{leaf}]
for _ in range(5):
    levels.append({v for t in levels[-1]for v in graft(t)})
assert list(map(len,levels))==[1,1,2,4,9,20]
leaf_six={add_leaf(t)for t in levels[4]}
assert len(leaf_six)==9 and all(len(t)>1 for t in leaf_six)

def ideal_output(t):
    return Q(1,gamma(t))
def high(t):
    if size(t)==6:
        assert len(t)>1
        return Q(6,gamma(t))
    assert size(t)<=5
    return Q(0)

for ts in levels[:4]:
    for t in ts:
        C=add_leaf(t)
        CC=add_leaf(C)
        U=(t,)
        CU=add_leaf(U)
        assert ideal_output(U)==ideal_output(t)-ideal_output(C)
        assert ideal_output(CU)==(ideal_output(t)-ideal_output(CC))/2
        top=Q(4,gamma(t)) if size(t)==4 else 0
        assert high(CU)+high(CC)/2 == Q(3,4)*top
        # The true root-leaf identities on any linear combination retain
        # only its degree-three leading model coefficient in C².
        assert high(CC)==top

# The two 2-by-2 moment matrices have positive principal minors.
v=[Q(1,i+2)for i in range(3)]
w=[Q(1,i+2)-Q(1,i+3)for i in range(3)]
assert v[0]>0 and v[0]*v[2]-v[1]**2==Q(1,72)
assert w[0]>0 and w[0]*w[2]-w[1]**2==Q(1,720)
print('9 actual leaf-six tests; true D(1), paid 3Δ/4 top coefficient, and both positive alias Gram matrices.')
