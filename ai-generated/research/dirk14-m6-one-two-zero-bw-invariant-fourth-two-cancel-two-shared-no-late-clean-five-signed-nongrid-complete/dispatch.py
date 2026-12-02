"""Independently audit that all physically admitted branch choices are assigned."""
from itertools import product
from sys import argv
assert argv[1:] in ([],["direct"])
# p after i2; outside count before fifth; p earlier than i1;
# a genuine outside between fifth and sixth. The last condition is
# used only in the straddle with no outside before fifth and p<i1.
rows=list(product((False,True),range(3),(False,True),(False,True)))
goal=(1,2,3,4,5,6)
def admissible(later,n,early,between):
    return not(later and (n==2 or early))
if not argv[1:]:
    seq=[]
    for later,n,early,between in rows:
        if not admissible(later,n,early,between):continue
        if later: seq.append(1)
        elif n: seq.append(n+1)
        elif not early: seq.append(4)
        elif between: seq.append(5)
        else: seq.append(6)
else:
    tests=(
        lambda a,n,p,h:a and n<=1 and not p,
        lambda a,n,p,h:not a and n==1,
        lambda a,n,p,h:not a and n==2,
        lambda a,n,p,h:not a and n==0 and not p,
        lambda a,n,p,h:not a and n==0 and p and h,
        lambda a,n,p,h:not a and n==0 and p and not h,
    )
    seq=[]
    for row in rows:
        v=tuple(i+1 for i,t in enumerate(tests) if t(*row))
        assert len(v)==int(admissible(*row))
        seq.extend(v)
assert tuple(sorted(set(seq)))==goal and len(seq)==16
print(len(seq),"admitted Boolean/count positions;",len(goal),"exact leaf routes; every physical case covered")
