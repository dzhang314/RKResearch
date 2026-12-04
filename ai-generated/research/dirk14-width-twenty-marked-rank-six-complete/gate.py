"""Coverage check for the exact original marked rank tuple."""
from itertools import product
import sys
mode=sys.argv[1]
assert mode in ("fast","direct")
# Attribute domains: live numerical pools, C(2), count of clean rows
# (0, 1, or at least 2), location when count is 1, and zero-repeat
# flag when count is 0. The degree-six clean-card premise pays literal origin.
states=[
    (live,c2,clean,location,repeat)
    for live,c2,clean in product((False,True),(False,True),range(3))
    for location in (("zero","proper")if clean==1 else ("irrelevant",))
    for repeat in ((False,True)if clean==0 else (None,))
]
names=("zero pools","non-C2","multiple cleans","proper clean",
       "literal clean origin","no clean with repeated zero","no clean without repeated zero")
def route(s):
    live,c2,clean,loc0,repeat=s
    if not live:return 0
    if not c2:return 1
    if clean>=2:return 2
    if clean==1:return 3 if loc0=="proper" else 4
    return 5 if repeat else 6
counts=[sum(route(st)==i for st in states)for i in range(len(names))]
assert sum(counts)==len(states) and all(counts)
if mode=="direct":
    tests=[
       lambda l,c,n,o,r:not l,
       lambda l,c,n,o,r:l and not c,
       lambda l,c,n,o,r:l and c and n>=2,
       lambda l,c,n,o,r:l and c and n==1 and o=="proper",
       lambda l,c,n,o,r:l and c and n==1 and o=="zero",
       lambda l,c,n,o,r:l and c and n==0 and r,
       lambda l,c,n,o,r:l and c and n==0 and not r,
    ]
    assert counts==[sum(int(bool(f(*st)))for st in states)for f in tests]
    assert all(sum(bool(f(*st))for f in tests)==1 for st in states)
for name,count in zip(names,counts):
    print(f"{name}: {count} ledger cases")
print("The original marked rank-six flag is exhausted; no claim about other rank tuples.")
