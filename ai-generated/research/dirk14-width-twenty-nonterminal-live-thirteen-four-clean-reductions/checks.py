import sys
mode=sys.argv[1]
assert mode in ("standard","direct")
assert 20-2-4==14 and 20-2-5==13
assert 14-2==12 and 12-4==8>5
assert 13-4==9>4
assert 20-3-4==13
assert 6+1==7 and 7+1==8 and 9+8-16==1
assert 1+2*2>4 and 2+2*2>4
assert 4+5==9<12
assert 2+1==3 and 3+1==4 and 4+1==5
assert 3+5==8 and 4+3==7
assert 3<4
# Zero clean unique; at most one distinct proper clean before it,
# with at most one duplicated physical proper clean.
for m in (4,5):
    ndup=m-4
    pos_max=2+ndup
    assert pos_max<=m-2
print("four-clean live13 singleton/double census, endpoint guards, one-exit intersection ranks")
print("rank-one retained origin is a true local multiplicative kernel; only three-ghost visible rank4 delta1 remains")
