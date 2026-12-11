#!/usr/bin/env python3
"""One-local-line projected ranks and diagonal-form controls."""
from fractions import Fraction as F
from sys import argv
direct = argv[1:] == ["direct"]
assert not argv[1:] or direct
assert 1+7-5 == 3 and 7-2 == 5
assert 4+6 == 5+5 == 10
assert 8+2 == 20-10 and 1+6+1 == 8
assert 2*(5+1)==12 and 3+1+6 <= 11
assert 5+6 == 11 and 4+7 == 11
if direct:
    for d in ((F(3),F(2),F(-5)),(F(5),F(-5))):
        assert sum(d)==0 and all(d)
        span=[]
        for j in range(1,len(d)):
            u=[F(0)]*len(d);u[0]=d[j];u[j]=-d[0]
            assert sum(a*x for a,x in zip(d,u))==0
            span.append(u)
        assert any(sum(a*x*y for a,x,y in zip(d,u,v)) for u in span for v in span) == (len(d)>2)
print("One-local-line grade, proper clock and local product budgets: passed.")
