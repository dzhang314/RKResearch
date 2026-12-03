#!/usr/bin/env python3
"""The normalized p-root raw value -4 is never the canonical P-value."""
for q,expected in ((653,348),(1373,79),(2029,159)):
    def D(x):
        return (132*x**5-330*x**4+300*x**3-120*x*x+20*x-1)%q
    roots=[x for x in range(q) if D(x)==0]
    assert 132%q and len(roots)==5 and 0 not in roots and 1 not in roots
    n=0; total=1
    for p in roots:
        t=p*pow(2,-1,q)%q
        for z in roots:
            if p==z: continue
            a=1;b=1
            for x in roots:
                if x!=p and x!=z:
                    a=a*(p-x)%q;b=b*(t-x)%q
            v=(a*pow(b,-1,q)+4)%q
            assert v
            total=total*v%q;n+=1
    assert (n,total)==(20,expected)
    print(f"Exact split {q}: all {n} canonical guards, product {total}.")
