"""Independent size-partition census and recursive exact real tableau evaluation."""
from functools import lru_cache
from math import prod
from control import A,b,O,Z,sg

# Construct each ordinary rooted tree from a multiset of earlier trees,
# using accumulated child sizes and sorted indices rather than leaf grafts.
T={1:[()]}
for n in range(2,11):
    bank=[(m,z)for m in range(1,n)for z in T[m]]
    @lru_cache(None)
    def forest(i,h):
        if h==0:return ((),)
        out=[]
        for j in range(i,len(bank)):
            m,v=bank[j]
            if m>h:break
            out.extend((v,)+z for z in forest(j,h-m))
        return tuple(out)
    T[n]=list(forest(0,n-1))
    assert len(T[n])==len(set(T[n]))

@lru_cache(None)
def state(t,i):
    if not t:return O
    return prod(sum((x*state(w,j)for j,x in enumerate(A[i])),Z)for w in t)

@lru_cache(None)
def grade(t):
    return 1+sum(map(grade,t))

@lru_cache(None)
def pt(t):
    return grade(t)*prod(map(pt,t))

def elementary(t):
    return pt(t)*sum((x*state(t,j)for j,x in enumerate(b)),Z)

n=0
for k,v in T.items():
    for t in v:assert elementary(t)==O
    n+=len(v)
assert n==1205
failure=((),(),(),(),((),(),(),(),()))
assert grade(failure)==11 and sg(elementary(failure)-O)==-1
print("independent child-multiset recursion: all 1,205 rooted weights through ten and true size-eleven negative bush-parent defect")
