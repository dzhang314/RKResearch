from fractions import Fraction as Q
from itertools import combinations,product
import sys
mode=sys.argv[1]
assert mode in ("fast","direct")

for br,bs,yr in [(Q(3,7),Q(-2,9),Q(7,4)), (Q(-7,3),Q(21,13),Q(-3,8))]:
    if mode=="fast":
        wr,ws=-1/(br*yr),1/(bs*yr)
    else:
        # Solve the two rows by a direct 2 x 2 inverse.
        det=-bs*br*yr
        wr=bs/det
        ws=-br/det
    assert br*wr+bs*ws==0 and br*yr*wr==-1
    print("Exact second correction control:",str(wr),str(ws))
if mode=="fast":
    stairs=[]
    for e7,inc in product((14,15),product(range(1,4),repeat=4)):
        if e7+sum(inc)>20:
            continue
        q=[e7]
        for j in inc:
            q.append(q[-1]+j)
        stairs.append(tuple(q))
else:
    stairs=[(e7,*tail) for e7 in (14,15) for tail in combinations(range(e7+1,21),4)]
assert len(stairs)==20
assert [q for q in stairs if q[0]==15 and q[-1]<20]==[(15,16,17,18,19)]
print("Ordinary necessary integer staircases after rank-sixteen exclusion:",len(stairs))
print("Marked nonfull rank-fifteen staircase:",(15,16,17,18,19))
choices=[]
for f6,f7,delta in product(range(5,8),range(6,10),(0,1)):
    if f7+8-delta!=15 or f7<=f6:
        continue
    if delta and (f7==f6+1 or f6==5):
        continue
    choices.append((f6,f7,delta,19-(f6+7)))
assert choices==[(5,7,0,7),(6,7,0,6),(6,8,1,6)]
print("Marked nonfull F6,F7,delta,terminal-zero M7 ranks:",choices)
print("Width-20 terminal-one normalization and true rank window checks PASS.")
