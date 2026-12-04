from fractions import Fraction as Q
from itertools import product
from sys import argv
fast=argv[1]=='fast'
for r in range(1,5):
    for j in (0,1):
        # j is the at-most-one extra grade-six direction when f5=4.
        allowed=[m for m in range(1,21) if any(z<=r+j and m-z<=r
                                             for z in range(m+1))]
        assert max(allowed)==2*r+j
print("A local rank-r core supports at most 2r or 2r+1 physical missing-line entries, according to f5.")

for a,d,B,L in product(map(Q,(-2,0,1,3)),map(Q,(-1,0,1,2)),map(Q,(-2,3)),map(Q,(-3,2))):
    if a==d or d==1:continue
    de,al=1-d,1-a
    h=de+de*de/(2*(d-a))
    rt=-(h-de)*B/L
    if fast:
        assert (d-a)*(h-de)==de*de/2 and rt
        assert de*(h-de/2)*B==-L*al*rt
    else:
        # Restore the true adjoint correction to the single shifted-live row.
        original=[B*de**(j-1)*(h-de/Q(j))+L*al**(j-1)*rt for j in range(1,6)]
        assert original[0]==original[1]==0
        assert original[2] or original[3]
        if original[2]==0:assert h/de==Q(1,4) and al/de==Q(1,3)
assert Q(1,4)-Q(1,4)-Q(1,3)**3*(Q(1,4)-1)==Q(1,36)
print("A failed terminal fold has one literal shifted suffix weight and the exact diagonal equation.")
print("At that row the third and fourth original defects cannot both vanish; the zero-third fourth ratio is 1/36.")
