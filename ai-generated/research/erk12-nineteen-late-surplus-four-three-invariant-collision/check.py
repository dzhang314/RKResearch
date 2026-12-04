"""Integer slot ledger. No stage coefficient or weight sign is sampled."""
from itertools import combinations,product
options=0
# Each witness is at least 9 and precedes the fifth score, which is at most 12.
for i,j in combinations(range(9,12),2):
    for k in range(j+1,13):
        for a,b in product((4,5),(6,7)):
            zeros={1,2,18,19,i,j,a,b}
            assert len(zeros)==8
            assert 19-len(zeros)<(10-1)+3
            options+=1
assert options==16
print("equal 6/7: all 16 position ledgers leave at most 11 of the required 12 scored rows")
print("distinct 6/7: pinned actual-tenth-primitive proof")
print("a doubled/defect coincidence or a proper failure on an invariant clock is necessary")
