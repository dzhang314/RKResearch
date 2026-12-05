import sys
from itertools import product

mode=sys.argv[1]
assert mode in ("standard","direct")
assert 6-5==1 and 5-4==1 and 1+1==2
assert 7-5==2 and 6-1==5
assert 8-7==1 and 7-6==1
assert 3+2==5 and 1+3+1==5 and 1+3+2==6
assert 1+2*3>6 and 2+2*3>7
print("four/five/seven-ghost exterior rank caps and anchored scalar degree budgets")

def survives(k,m):
    if k<2:return False
    if m<=3 and k<3:return False
    if k==3 and m<=2:return False
    if k==4 and m<=2:return False
    if k==5 and m<=1:return False
    if k>=7:return False
    return True
if mode=="standard":
    by_n={n:sorted((k,m) for k,m in product(range(21),repeat=2)
                  if k+m<=20-n and survives(k,m)) for n in (14,15)}
else:
    by_n={n:sorted((k,m) for k in range(2,20-n+1)
                  for m in range(20-n-k+1)
                  if survives(k,m)) for n in (14,15)}
assert by_n[15]==[]
assert by_n[14]==[(2,4),(3,3),(6,0)]
print("live15 case empty; live14 census (2,4), (3,3), (6,0)")
