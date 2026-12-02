"""Separate literal path enumeration, signed near-full cuts, and inter-level cancellation."""
from itertools import combinations, combinations_with_replacement
from math import prod
from random import Random
from collections import Counter

def rows(N,b,c,m):
    v=[1]*len(b)
    for k in range(7):
        v=([(c[i]-m[k])*e for i,e in enumerate(v)] if k in m else
           [sum(a*x for a,x in zip(r,v)) for r in N])
    return sum(w*x for w,x in zip(b,v))

def literal(N,b,c,m):
    result=0
    for p in combinations(range(len(b)),8-len(m)):
        w=b[p[-1]]*prod(N[j][i] for i,j in zip(p,p[1:]))
        if not w:continue
        z=0
        for k in range(7):
            if k in m:w*=c[p[z]]-m[k]
            else:z+=1
        result+=w
    return result

def low():
    tally=Counter()
    for extras in range(4):
        for twin in combinations_with_replacement(range(7),extras):
            h=[j for j in range(7) for _ in range(1+twin.count(j))]
            n=len(h); d=[k for k in range(1,6) if h.count(k)==1]
            assert len(d)>=2
            rng=Random(10+sum(t*t for t in twin))
            N=[[rng.choice([-3,-2,1,3]) if h[j]<h[i] else 0 for j in range(n)] for i in range(n)]
            b=[rng.randint(-2,3) for _ in h];b[-1]=1
            c=[-2+sum(a) for a in N]
            for k in d:
                m={k:c[h.index(k)]}
                assert rows(N,b,c,m)==literal(N,b,c,m)==0
                tally['ones']+=1
            for k,t in combinations(d,2):
                m={k:c[h.index(k)],t:c[h.index(t)]}
                assert rows(N,b,c,m)==literal(N,b,c,m)==0
                tally['twos']+=1
            tally['skip_edges']+=sum(bool(N[i][j]) for i in range(n) for j in range(i) if h[i]>=h[j]+2)
            tally['individual_silent']+=b.count(0)
            tally['profiles']+=1
    print('height-six literal profiles, one-mark and two-mark zeros:',
          tally['profiles'],tally['ones'],tally['twos'])
    print('signed controls: skipped levels, individually silent rows:',tally['skip_edges'],tally['individual_silent'])

def cancelled():
    # Interior singleton cuts at 1,2,4,5. Both routes 2->3->4 are
    # nonzero; opposite signs make the complete two-hop entry zero.
    h=[0,1,2,3,3,4,5,6,7];n=len(h)
    N=[[int(h[j]+1==h[i]) for j in range(n)] for i in range(n)]
    N[5][4]=-1
    for i in range(n):
        for j in range(i):
            if h[i]>h[j]+1:N[i][j]=(-1)**(i+j)*(2+i%3)
    b=[0,2,0,1,-1,0,0,0,1]; c=[2+sum(a) for a in N]
    assert N[3][2]*N[5][3]==1 and N[4][2]*N[5][4]==-1
    assert sum(N[5][j]*N[j][2] for j in range(n))==0
    live=[prod(N[j][i] for i,j in zip(p,p[1:]))*b[p[-1]] for p in combinations(range(n),8)]
    assert sorted(x for x in live if x)==[-1,1]
    for m in ({},{1:c[h.index(1)]},{4:c[h.index(5)]},{1:c[h.index(1)],4:c[h.index(5)]}):
        assert rows(N,b,c,m)==literal(N,b,c,m)==0
    print('height-seven middle: two live seven-edge path weights -1, +1; four literal outer words zero')
if __name__=='__main__':low();cancelled()
