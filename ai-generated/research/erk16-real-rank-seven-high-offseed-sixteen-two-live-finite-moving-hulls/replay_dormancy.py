from fractions import Fraction as F
from itertools import combinations, permutations

def run(p):
    P=[F(-1,1430),F(7,286),F(-7,26),F(35,26),F(-7,2),F(49,10),F(-7,2),F(1)]
    P=[f.numerator*pow(f.denominator,-1,p)%p for f in P]
    def ev(J,x):
        r=0
        for u in reversed(J): r=(r*x+u)%p
        return r
    rr=[x for x in range(p) if ev(P,x)==0]
    assert len(rr)==7 and 0 not in rr and 1 not in rr
    def poly(xs):
        c=[1]
        for x in xs:
            d=[0]*(len(c)+1)
            for i,a in enumerate(c): d[i]=(d[i]-x*a)%p;d[i+1]=(d[i+1]+a)%p
            c=d
        return c
    def I(P,a,k):
        return sum(b*pow(a,j+k+1,p)*pow(j+k+1,-1,p) for j,b in enumerate(P))%p

    answer=[1,1]
    counts=[0,0]
    for endpoint in (False,True):
        for selection in combinations(rr,3 if endpoint else 4):
            J=poly([*selection,1] if endpoint else selection)
            for a in rr:
                answer[endpoint]=answer[endpoint]*I(J,a,1)%p
                counts[endpoint]+=1
    assert counts==[245,245]
    expected={1033:[789,6],100483:[77279,49353]}
    assert answer==expected[p] and all(answer)
    print(p,counts,answer)
for p in (1033,100483):run(p)
