"""Standalone classical rooted-tree conditions on the literal F_193 CSV."""
from collections import Counter
from functools import lru_cache
from math import factorial, prod
from pathlib import Path
import csv

p = 193
root = Path(__file__).absolute().parent
with (root / 'tableau-F193.csv').open() as f:
    r = list(csv.DictReader(f))
s = len(r)
b = [int(x['b']) for x in r]
A = [[int(x[f'a{j}']) for j in range(1, s+1)] for x in r]
assert s == 13 and all(A[i][i] == 127 and not any(A[i][i+1:])
                       and sum(A[i]) % p == int(x['c']) for i, x in enumerate(r))

def advance(v):
    return [sum(a*y for a, y in zip(row, v)) % p for row in A]

tree_bank = [()]  # nested tuples, with sorted integer child IDs
sizes = [1]
facts = [1]
stages = [advance([1]*s)]
counts = Counter({1:1})
assert sum(b) % p == 1
for size in range(2, 10):
    cut = len(tree_bank)

    @lru_cache(None)
    def forests(left, next_id):
        if left == 0:
            return {()}
        ans = set()
        for i in range(next_id, cut):
            if sizes[i] > left:
                break
            ans.update((i,)+tail for tail in forests(left-sizes[i], i))
        return ans

    for forest in sorted(forests(size-1, 0)):
        dens = size*prod(facts[i] for i in forest)
        v = [prod(stages[i][j] for i in forest) % p for j in range(s)]
        assert dens*sum(x*y for x,y in zip(b,v)) % p == 1
        tree_bank.append(forest)
        sizes.append(size)
        facts.append(dens)
        stages.append(advance(v))
        counts[size] += 1
assert [counts[i] for i in range(1,10)] == [1,1,2,4,9,20,48,115,286]
v = [1]*s
for _ in range(9):
    v = advance(v)
assert (factorial(10)*sum(x*y for x,y in zip(b,v))-1) % p == 172
print("F_193 literal CSV: 13 stages, diagonal 127, 486 exact conditions, order-ten chain residual 172.")
