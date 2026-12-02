"""Enumerate true ordered paths independently of all matrix, height, and scalar Lean proofs."""
from itertools import combinations
from random import Random
from math import prod
from collections import Counter

def scalar(N,b,clock,earlier,later):
    marks={r:v for r,v in earlier}
    for r,v in later:
        assert r-1 not in marks;marks[r-1]=v
    n=len(b);total=0
    for path in combinations(range(n),8-len(marks)):
        a=b[path[-1]]*prod(N[j][i] for i,j in zip(path,path[1:]))
        if not a:continue
        k=0
        for slot in range(7):
            if slot in marks:a*=clock[path[k]]-marks[slot]
            else:k+=1
        total+=a
    return total
def fixture(S,glue,seed):
    h=[r for r in range(8) for _ in range(1+(r in range(1,7) and r not in S))]
    n=len(h);assert n==10
    rng=Random(seed);g=-3
    N=[[rng.choice([-5,-3,2,4]) if j<i and h[j]<h[i] else 0 for j in range(n)] for i in range(n)]
    if glue:
        # For each height >=2 this alters only a skip tap, never a consecutive donor.
        # Make all these genuine row-sum clocks match the first height-one clock.
        h1=sum(N[h.index(1)])
        for i in range(n):
            if h[i]>=2:N[i][0]=h1-sum(N[i][1:])
    b=[rng.choice([-2,0,1,3]) for _ in h]; b[-1]=1
    clock=[g+sum(row) for row in N]
    sites=[(r,clock[h.index(r)]) for r in S]
    a,k,l,d=sites;l7=scalar(N,b,clock,[],[])
    tests=[([a],[l]),([a],[d]),([k],[d]),([a],[l,d]),([a,k],[d])]
    for e,f in tests:
        assert l7*scalar(N,b,clock,e,f)==scalar(N,b,clock,e,[])*scalar(N,b,clock,[],f)
    return b.count(0),sum(bool(N[i][j]) for i in range(n) for j in range(i) if h[i]>h[j]+1),len(set(x for _,x in sites))<4,l7==0
def main():
    tally=Counter()
    for case,S in enumerate(combinations(range(1,7),4)):
        for glue in (False,True):
            z,skip,repeat,dead=fixture(S,glue,181+case)
            tally.update(n=1,tests=5,silent=z,skip=skip,repeat=int(repeat),zeroTall=int(dead))
    print('four-height layouts, literal signed tableaux, genuine 2x2 minors:',15,tally['n'],tally['tests'])
    print('individually silent rows, skip taps, controls with coincident marked clocks:',
          tally['silent'],tally['skip'],tally['repeat'])
    assert tally['repeat']>=15
if __name__=='__main__':main()
