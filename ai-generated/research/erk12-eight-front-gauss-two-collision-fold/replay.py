"""Finite exact support check for the two-clock-collision continuation."""
from itertools import combinations
O,END,MID,FIRST=0,1,2,3
H=set(range(3,8)); ACT=set(range(8,14)); T=13
ANCHOR={O,END,MID}; ALL=set(range(14))
E={MID}|H;G={MID,END}|H
def partition(ps):
    used=set().union(*ps)
    return list(ps)+[{i}for i in sorted(ALL-used)]
def valid(part):
    return all(len(s&ANCHOR)<=1 and len(s&ACT)<=1 and not({O}&s and s&ACT)
               and not({FIRST}&s and s&ANCHOR)for s in part)
def count(part,S):return sum(bool(s&S)for s in part)
def killed_pools(part,S,D,k):
    live=S&D
    assert count(part,live)<=k
    return {i for i in live if any(s&live=={i}for s in part)}
def v_reduce(part,truth):
    # Actual tableau row difference at terminal versus matched earlier
    # row, or versus the affine combination.
    S=ALL-{T}
    U=killed_pools(part,S,E-truth,5)
    assert {MID,FIRST}<=U or bool({MID,FIRST}&U)
    S-={MID,FIRST}&U
    if count(part,S)>10:
        assert END in killed_pools(part,S,G-truth,4)
        S.remove(END)
    assert count(part,S)<=10
    return S
def w_reduce(part,other,truth):
    # Difference of the two earlier rows known to match through size 10.
    i=max(other)
    S=set(range(i))
    if other&ACT:
        assert {MID,FIRST}<=killed_pools(part,S,E-truth,4)
        S-={MID,FIRST}
        assert END in killed_pools(part,S,G-truth,3)
        S.remove(END)
    assert len(S)<=9 and count(part,S)==len(S)
stats=[0,0,0,0]
pairs=[set(q)for q in combinations(ALL,2)]
for p,q in combinations(pairs,2):
    if p&q: continue
    part=partition([p,q])
    if not valid(part)or T not in p|q:continue
    pair,other=(p,q)if T in p else(q,p)
    h=next(iter(pair-{T}))
    if h not in H-{FIRST}:continue # Size ≤7 mismatch with active terminal.
    # Only terminal pair initially known to match through size 11.
    S=v_reduce(part,{h})
    assert all(len(s&S)<=1 or s==other for s in part)
    stats[0]+=1
    if other&ACT:
        j=next(iter(other-ACT))
        if j not in H-{FIRST}:continue # Earlier active pair also matches through size 10.
        w_reduce(part,other,{h,j})
    else:
        w_reduce(part,other,{h})
    stats[1]+=1
for p in combinations(ALL,3):
    p=set(p);part=partition([p])
    if T not in p or not valid(part):continue
    early=p-{T}
    # Exactly two nonzero adjoint coordinates.
    for h in early&(H-{FIRST}):
        S=v_reduce(part,{h})
        assert all(len(s&S)<=1 or s==p for s in part)
        w_reduce(part,early,{h})
        stats[2]+=1
    # Three nonzero coefficients; square identities imply order-six
    # matching separately, which forbids the midpoint and first helper.
    if early&{O,MID,FIRST}:continue
    S=v_reduce(part,early)
    assert all(len(s&S)<=1 or s==p for s in part)
    w_reduce(part,early,early)
    stats[3]+=1
print('exact support and causal counts',stats,flush=True)
