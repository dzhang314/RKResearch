#!/usr/bin/env python3
"""Check the original low-rank and four-gain allocations independently."""
from itertools import combinations

exact = {
    (15,16,17,18,19), (14,15,16,17,18), (14,16,17,18,19),
    (14,15,17,18,19), (14,15,16,18,19), (14,15,16,17,19),
}
seen = set(combinations(range(14,20),5))
assert seen == exact
c2 = {(f6,f7) for f6 in (5,6) for f7 in range(5,8) if f6 < f7}
assert c2 == {(5,6),(5,7),(6,7)}
nc = {(f7,delta,f7+8-delta)
      for f7 in (7,8) for delta in (0,1)
      if 14 <= f7+8-delta <= 15}
assert nc == {(7,1,14),(7,0,15),(8,1,15)}
print("Six physical ordinary allocations:", sorted(seen))
print("C(2) low pure ranks:", sorted(c2))
print("Non-C(2) (f7, scalar loss, e7):", sorted(nc))

