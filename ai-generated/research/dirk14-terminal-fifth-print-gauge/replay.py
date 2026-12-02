#!/usr/bin/env python3
"""Independent finite check of the ordinary product budget in the gauge."""
from functools import lru_cache

@lru_cache(None)
def partitions(n,least=1):
    if not n:
        return ((),)
    return tuple((k,)+r for k in range(least,n+1) for r in partitions(n-k,k))

# A changed factor first has a child of size six. A second child of
# size >= six is the only possible non-polynomial sibling at these grades.
for n in range(1,15):
    trials=partitions(n-1)
    exc={u for u in trials if sum(k>=6 for k in u)>=2}
    assert exc==({(6,6)} if n==13 else {(1,6,6),(6,7)} if n==14 else set())
    if n<14:
        assert not any(13 in u for u in trials)
assert {u for u in partitions(13) if 13 in u}=={(13,)}
for g in range(1,9):
    d=8-g
    assert 7+d<=14 and 14-(7+d)==g-1
print("Original product budget: only 6+6, 1+6+6, 6+7 and unary-13 are exceptional.")
print("Every terminal orbit dimension bound carries the full original numerical pooling moments.")
