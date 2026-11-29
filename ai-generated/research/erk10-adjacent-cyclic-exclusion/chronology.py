#!/usr/bin/env python3
"""Physical indices only. Exhaust all choices of the ordered marked/dormant sites.
No modular field or floating-point test is used. The algebra supplying the
necessary short-front and contact predicates is in README.md."""
from itertools import combinations, permutations

I=set(range(4,14))
F=list(range(4,9))
R4=list(range(12,7,-1))
R5=list(range(13,7,-1))

def short(pos, a, dormant, known_nonend, nmarks, need=1):
    """None: broken by a dormant/repeated a. False: no legal distinct front.
    True: distinct legal front, which forces the shared physical 8 to 0 or 1.
    The only possible repeated tag inside an invoked short front is a."""
    if any(i in dormant for i in pos) or len(set(pos)&a)>=2:
        return None
    if 8 in known_nonend: return False
    if len(set(pos[:-1])&nmarks)<need:return False
    # penultimate fitted clock is 2/5 (reflected on the reverse side);
    # neither 2/5 nor 3/5 is a Lobatto root.
    if pos[-2] in known_nonend:return False
    return True

def both(left,right):
    return left is not False and right is not False and not (left is True and right is True)

def narrow(a, df=(), dr=(), extra=(), alpha=False):
    other=set(extra)
    a=set(a); f=short(F,a,set(df),a|other,a)
    r=short(R5 if alpha else R4,a,set(dr),a|other,
            (a|other) if alpha else a,2 if alpha else 1)
    return both(f,r)
def table():
    counts={}
    def record(name, test):
        old=counts.setdefault(name,[0,0]);old[0]+=1;old[1]+=int(test)

    for a in combinations(range(4,13),2):
        for r in sorted(I-{13,*a}):
            # Other uniform pair OR unequal origin pair is at r,13.
            # Its single peer is regular in both short fronts.
            record("10 active: a-pair and other calibrated pair",narrow(a))
        record("10 active: interior triple, no corrected dormant",narrow(a))
        for j,k in permutations(a):
            # One effective dormant j, the other marked row k before it in reverse.
            record("10 active: interior triple, one corrected dormant",
                   k>j and narrow(a,dr={j}))
        record("9 active: physical 13 dormant at origin",narrow(a))
        record("9 active: physical 13 dormant at a",narrow(a))
        for j,k in permutations(a):
            # Old dormant j, old active k, changed to effective nonzero rows.
            record("9 active: physical 13 active, peer dormant at a",
                   k<j and narrow(a,df={j}))
    for a in combinations(range(4,14),2):
        for j in sorted(I-set(a)):
            # j is the sole dormant stage at a different interior root b.
            # It is reverse-active. The unbroken reverse long front needs
            # both old a copies among 7..13; old dormant requires earlier a.
            record("9 active: dormant at a different interior root",
                   min(a)>=7 and min(a)<j and narrow(a,df={j},extra={j},alpha=True))
    for k,(n,v) in counts.items():
        print(f"{n:3d} labelled assignments, {v} survive: {k}")
        assert v==0
if __name__=="__main__":table()
