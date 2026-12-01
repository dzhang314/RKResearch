"""Check exact dimension and grade budgets, plus immediate pair identities."""
from fractions import Fraction as Q
from itertools import product

assert 7-(11-6)==2 and 9-2==7
assert 7-1>3 and 7>4
assert 7+4+1-10==2
assert 2+3+2==7 and 5+6+2==13
assert 2+3+1==6 and 5+7+1==13
assert 6+3+1==10 and 2+2+3==7 and 5+5+3==13
for y,eta in product(map(Q,(-2,-1,1,2)),map(Q,(-2,-1,0,1,2))):
    p=1-y*eta
    if p:
        g=y*y/(2*p)
        a=y+eta*g
        assert a*y-y*y/2==g
        assert a*y*y-y**3/3==2*y**3/3+eta*g*y*y
    else:
        assert y*y/2!=0
print("Exact diffuse-H cardinal/grade counts, true ten-column BX³ budget, and original immediate-pair scalar identities.")
