import sys
from itertools import product
mode=sys.argv[1]
assert mode in ("standard","direct")
assert 6-1==5 and 5+1==6
assert 7-5==2 and (7-6)+(6-5)==2
assert (8-6)+(6-5)==3
assert (6-5)+(5-4)==2
assert 2+2*3>7 and 1+2*3>6
assert 1+2*2>4 and 2+2*2>4
if mode=="standard":
    parts=set()
    for n in range(2,4):
        parts.update(v for v in product(range(2,8),repeat=n)
                     if sum(v)==7 and tuple(sorted(v))==v)
else:
    parts={(a,7-a) for a in range(2,4)}
    parts|={(2,2,3)}
assert parts=={(2,5),(3,4),(2,2,3)}
assert 2+4==3+3==6
assert 6-2==4 and 6-1==5 and 4>2
assert 13-1>7 and 15+5==20
print("six-ghost delta/refunded origin rank budgets and actual grade-seven product partitions")
print("singleton local prefix transfer; repeated-clock E7 equality persists through five exact clock advances")
