"""Two-dimensional physical contrast budget at the regular co-located double."""
from itertools import product
# Nondirty T and model groups each nonempty; the dirty support group may be empty.
# Distinct identical-profile groups contribute sum(size-1) contrasts.
for group,expected in [(0,(3,1)),(1,(2,2)),(2,(2,1))]:
    got=set()
    for n,m,h in product(range(2,6),range(1,6),range(5)):
        if [n,m,h][group] < (3 if group==0 else 2):continue
        if n-1+m-1+max(h-1,0)<=2:got.add((n,m))
    assert got=={expected}
assert [(n,m) for n,m in product(range(2,6),repeat=2) if n-1+m-1<=2]==[(2,2)]
assert 19-8<12
assert 19-9-1<10
print("stationary nondirty group sizes for d on T/model/dirty: 3+1, 2+2, 2+1")
print("nonstationary support: exactly two literal pairs; both orientations retained")
print("equal 6/7 excluded; early nonmodel peer at 3, 6, 7, 8, or 9")
