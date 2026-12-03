#!/usr/bin/env python3
"""Exact grade ledger and a synthetic zero-column substitution fixture."""
from sys import argv
direct=len(argv)==2 and argv[1]=="direct"
assert direct or len(argv)==1

p=14
first_source=8
first_changed=first_source+1
assert 2*first_changed>p-1 and p-1-first_source==5
for source in range(first_source,p-1):
    for outer in range(p-1-source):
        assert outer+1<=5
print("Single high factor: first source grade 8, first changed grade 9, outer context including its edge costs at most five.")

n=15
old=[None]+list(range(n-1))
new=old[:]
new[9]=7
assert new[9]<9 and 8 not in new
assert [i for i,j in enumerate(old) if j==8]==[9]
full=(1<<n)-1
if direct:
    def advance(bits,A):
        return sum(1<<i for i,j in enumerate(A) if j is not None and ((bits>>j)&1))
    V={1:{(full,full)}}
    for size in range(2,16):
        # Dynamic enumeration of all possible stage-profile pairs of
        # rooted trees: child factors multiply coordinatewise, so only
        # exact pairs of bit masks need be retained.
        C={0:{(full,full)}}
        for budget in range(1,size):
            C[budget]=set()
            for child in range(1,budget+1):
                for u,v in V[child]:
                    a,b=advance(u,old),advance(v,new)
                    C[budget].update((a&s,b&t) for s,t in C[budget-child])
        V[size]=C[size-1]
        if size<=8:
            assert all(((a>>7)&1)==((a>>8)&1) for a,b in V[size])
        if size<=14:
            assert all(((a>>14)&1)==((b>>14)&1) for a,b in V[size])
    tall=full,full
    for _ in range(14):
        tall=advance(tall[0],old),advance(tall[1],new)
    assert tuple((a>>14)&1 for a in tall)==(1,0)
else:
    def lengths(A):
        d=[]
        for j in A:
            d.append(0 if j is None else d[j]+1)
        return d
    D,E=lengths(old),lengths(new)
    assert D[7]==7 and D[8]==8
    # On these single-predecessor rows every exact rooted value is
    # the indicator that its tree height fits the predecessor length.
    for size in range(1,15):
        assert all((h<=D[14])==(h<=E[14]) for h in range(size))
    assert 14<=D[14] and not 14<=E[14]
    paths=[14]
    for _ in range(6):
        paths.append(old[paths[-1]])
    assert paths[-1]==8 and 8 not in paths[:-1]
print("Synthetic column 8→7: exact equality of every rooted output through order 14, and strict tall-order-15 change.")
