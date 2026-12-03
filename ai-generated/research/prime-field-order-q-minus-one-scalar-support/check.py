"""Check finite-log weights and their support extrema directly."""
from collections import Counter

for q in (13, 17):
    values = [
        (1 + sum(pow(x, k, q) * pow(k, -1, q) for k in range(1, q))) % q
        for x in range(q)
    ]
    for a in range(q):
        for j in range(q-1):
            assert sum((v + a) * pow(x, j, q) for x,v in enumerate(values)) % q == pow(j+1,-1,q)
    fibre_sizes = Counter(values)
    floor = min(sum((v+a)%q != 0 for v in values) for a in range(q))
    assert floor == q - max(fibre_sizes.values())
    if q == 13:
        assert values == [1,1,8,9,1,7,5,4,5,7,1,9,8]
        assert fibre_sizes[values[pow(2,-1,q)]] == 1
    print(f"F_{q}: minimum support {floor}; omitting the half site forces {q-fibre_sizes[values[pow(2,-1,q)]]}")
