#!/usr/bin/env python3
"""Exhaustively audit the six physical positions and the two inner choices."""
from collections import Counter

summary=Counter()
for repeat in range(5):
    for position in range(repeat+1,6):
        word=list(range(5))
        word.insert(position,repeat)
        u=next(x for x in word if x!=0)
        a=next(x for x in word if x not in (0,u))
        z=word[-1]
        h=next(x for x in reversed(word) if x!=z)
        if z==0:
            summary['last zero']+=1
            continue
        if u==z:
            summary['shared outer']+=1
            continue
        roots=set(range(1,5))-{u,z}
        assert len(roots)==2
        witness=(a in roots,h in roots)
        assert any(witness), (word,u,a,h,z)
        if a==z:
            assert repeat==z
        if h in (0,u):
            assert repeat==h
        summary['both' if all(witness) else 'forward only' if witness[0] else 'reverse only']+=1
assert sum(summary.values())==15
for name,value in sorted(summary.items()):
    print(name,value)
