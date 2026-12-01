#!/usr/bin/env python3
"""Literal opposite fifteen-head count, independent of algebraic moments."""
from itertools import combinations
def okay(first,second):
    return second<=7 or (8<=second<=9 and first<=6)
def opp(first,second):
    return 16-second,16-first
n=0
for f,s in combinations(range(1,16),2):
    f0,s0=opp(f,s)
    if okay(f,s):
        assert not okay(f0,s0)
        assert f0>=7
        if 8<=s<=9:
            assert s0>=10
    assert opp(f0,s0)==(f,s)
    n+=1
assert n==105
print("all 105 literal ordered pairs: two good chronology gates cannot coexist")
print("in a bank opposite a good bank, first mark is at least seven")
